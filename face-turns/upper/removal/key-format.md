# Coset keys in down/L.0 to L.23 (and safe*.bin)
Little-endian u64, one coset per orbit of the 4 symmetries that keep the face pair (the smallest key of the orbit).
Geometry is geo.h. Sticker = 3*corner + twist, 0 to 59.
- Faces of the pair: face 0 (corners 15 16 17 18 19) and face 1 (corners 12 13 14 18 19). Corner 19 is held fixed: it is at sticker 57.
- The key packs 7 values of 6 bits, highest first (first value = key>>36&63): the sticker location of reference sticker 3*c, for piece c = 18, 16, 14, 12, 13, 15, 17 in that order.
- Bit 63 is set only in safe*.bin.
- L.* are leftovers after at most 8 starting routes per coset, so they are a superset of the cosets with no safe pair. Level 11 cosets (no neighbour at level 9) are counted in log.txt but are NOT in the list. They need no treatment, because every full position has some face pair at level 10 or less. `left.cpp` writes what survives when every route is tried: 20 bytes (sticker location of 3*c for c = 0 to 19, one element of the coset, a 10-turn word) then a 40-byte bitmap over the 288 length 16 elements, sorted as in left.cpp.
