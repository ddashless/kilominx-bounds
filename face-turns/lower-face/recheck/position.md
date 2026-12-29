# Position for the Kilominx face-turn lower bound of 19

Position and conventions only. This file was the only input that both programs share.

Faces are 0 to 11. A corner is named by its three faces.

## Neighbours of each face, clockwise seen from outside

- 0: 2 9 6 4 8
- 1: 3 10 4 6 11
- 2: 0 8 5 7 9
- 3: 1 11 7 5 10
- 4: 0 6 1 10 8
- 5: 2 8 10 3 7
- 6: 0 9 11 1 4
- 7: 2 5 3 11 9
- 8: 0 4 10 5 2
- 9: 0 2 7 11 6
- 10: 1 3 5 8 4
- 11: 1 6 9 7 3

A turn `f+k` rotates face f by k x 72 degrees COUNTERCLOCKWISE seen from outside (k = 1 to 4). Sequences are applied left to right. Face names stay fixed in space.

## Position

| Place = corner number (faces clockwise from outside, lowest first) | p[i]: corner now there | t[i]: twist |
|---|---|---|
| 0 = (0, 8, 2) | 11 = (2, 8, 5) | 1 |
| 1 = (0, 2, 9) | 12 = (2, 7, 9) | 2 |
| 2 = (0, 6, 4) | 7 = (1, 4, 6) | 0 |
| 3 = (0, 4, 8) | 16 = (4, 10, 8) | 2 |
| 4 = (0, 9, 6) | 18 = (6, 9, 11) | 1 |
| 5 = (1, 3, 10) | 1 = (0, 2, 9) | 1 |
| 6 = (1, 11, 3) | 0 = (0, 8, 2) | 2 |
| 7 = (1, 4, 6) | 13 = (3, 7, 5) | 0 |
| 8 = (1, 10, 4) | 8 = (1, 10, 4) | 0 |
| 9 = (1, 6, 11) | 9 = (1, 6, 11) | 0 |
| 10 = (2, 5, 7) | 10 = (2, 5, 7) | 0 |
| 11 = (2, 8, 5) | 6 = (1, 11, 3) | 0 |
| 12 = (2, 7, 9) | 5 = (1, 3, 10) | 0 |
| 13 = (3, 7, 5) | 2 = (0, 6, 4) | 0 |
| 14 = (3, 5, 10) | 4 = (0, 9, 6) | 0 |
| 15 = (3, 11, 7) | 3 = (0, 4, 8) | 0 |
| 16 = (4, 10, 8) | 15 = (3, 11, 7) | 1 |
| 17 = (5, 8, 10) | 17 = (5, 8, 10) | 0 |
| 18 = (6, 9, 11) | 14 = (3, 5, 10) | 2 |
| 19 = (7, 11, 9) | 19 = (7, 11, 9) | 0 |

p = [11, 12, 7, 16, 18, 1, 0, 13, 8, 9, 10, 6, 5, 2, 4, 3, 15, 17, 14, 19]
t = [1, 2, 0, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0]

p[i] is the corner that is now in place i. The twist t[i] is the index, 0 to 2 in the clockwise face triple of place i, of the face that shows the first-listed colour of corner p[i]. So colour j of corner p[i] is on face (t[i]+j) mod 3 of place i, and a twist of 1 is one third-turn clockwise from outside.

## Sequence from solved
90 turns, applied left to right, not optimal:

9+4 5+2 2+1 7+1 6+4 0+3 11+4 6+4 9+1 6+1 11+1 6+4 9+4 6+1 0+2 6+1 7+4 2+4 5+3 9+1 4+3 6+1 11+3 6+2 11+4 6+4 9+1 6+1 11+1 6+4 9+4 6+4 11+2 6+4 4+2 3+2 11+4 0+2 9+3 6+2 11+4 6+4 9+1 6+1 11+1 6+4 9+4 6+4 9+2 0+3 11+1 3+3 10+2 0+2 8+1 0+4 9+3 0+3 11+4 6+4 9+1 6+1 11+1 6+4 9+4 6+1 0+2 9+2 0+1 8+4 0+3 10+3 11+2 0+3 2+2 9+2 0+4 11+4 6+4 9+1 6+1 11+1 6+4 9+4 6+1 0+1 9+3 2+3 0+2 11+3
