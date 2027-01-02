(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffSpec
     HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 
 
Definition PBL_R128 : list Z := [2; 5; 5; 5; 5; 4; 3; 4; 4; 4; 15; 15; 15; 15; 15; 15; 5; 3; 4].
Definition PBL_R256 : list Z := [2; 5; 5; 5; 5; 4; 4; 4; 4; 5; 4; 4; 15; 15; 15; 15; 5; 3; 5].
Definition pbl_R (n y : Z) : Z := nth (Z.to_nat y) (if n =? 128 then PBL_R128 else PBL_R256) 15.
 
Definition pbl_mun (n : Z) : Z := if n =? 128 then 9 else 8.
 
Definition PBL_CH : Z := 86.

 
 
 


Definition Rp3 (R : Z -> Z) (l : Z) : Z := Z.max (3 * R l) (R 16 + 2).


Definition zgap1 (R : Z -> Z) (g : Z) : Z :=
  if g <=? 0 then 0 else if g <=? 2 then g * R 0 else if g <=? 10 then R 17 + 3 else R 18 + 7.
Fixpoint zgapn (R : Z -> Z) (k : nat) (g : Z) : Z :=
  match k with
  | O => zgap1 R g
  | S k' => if g <=? 138 then zgap1 R g else R 18 + 7 + zgapn R k' (g - 138)
  end.
 
Definition zgap (R : Z -> Z) (g : Z) : Z := zgapn R 2 g.
Fixpoint hsplit3_go (R L : Z -> Z) (k : nat) (c prev : Z) : Z :=
  match k with
  | O => 0
  | S k' => if L c =? 0 then hsplit3_go R L k' (c + 1) prev
            else Rp3 R (L c) + 3 * zgap R (c - prev - 1) + hsplit3_go R L k' (c + 1) c
  end.


Definition hsplit3 (R L : Z -> Z) (mx : Z) : Z := hsplit3_go R L (Z.to_nat (mx + 1)) 0 (-1).

 
 
 


Record pbl_prices := {
  pP1 : Z; pP2 : Z; pP3 : Z;      
  pK1 : Z; pK2 : Z;               
  pN : Z; pM : Z; pE : Z;         
  pq : Z -> Z; pr : Z -> Z;       
  pu : Z -> Z; pv : Z -> Z }.     

 
Definition PBL_KR : Z := 32768.
Definition PBL_K : Z := 61440 * PBL_KR.
 
Definition lextra (k : Z) : Z := arr_get extra_lbits_a (k - 257).
Definition dextra (d : Z) : Z := arr_get extra_dbits_a d.
Definition stat_lenL (c : Z) : Z := if c <=? 143 then 8 else if c <=? 255 then 9 else if c <=? 279 then 7 else 8.

 
Definition pbl_hshare (n : Z) (l g : Z) : Z := (20 - pbl_mun n) * 1024 * (Rp3 (pbl_R n) l + 3 * zgap (pbl_R n) g) * PBL_KR.
 
Definition pbl_share_lit (n l f g : Z) : Z := pbl_hshare n l g + pbl_mun n * 3072 * f * (9 - l) * PBL_KR.
Definition pbl_price_lit (P : pbl_prices) (l f g : Z) : Z :=
  60 * (pP1 P * (g + 1) * PBL_KR + pK1 P * 2 ^ (15 - l) + pN P * f * PBL_KR).
 
Definition pbl_share_eob (n l g : Z) : Z := pbl_hshare n l g + pbl_mun n * 3072 * (7 - l) * PBL_KR.
Definition pbl_price_eob (P : pbl_prices) (l g : Z) : Z :=
  60 * (pP1 P * (g + 1) * PBL_KR + pK1 P * 2 ^ (15 - l) + pE P * PBL_KR).
 
Definition pbl_share_len (n : Z) (P : pbl_prices) (k l f g : Z) : Z :=
  pbl_hshare n l g + f * (pbl_mun n * 3072 * (stat_lenL k - l) + 60 * pu P (l + lextra k)) * PBL_KR.
Definition pbl_price_len (P : pbl_prices) (k l f g : Z) : Z :=
  60 * (pP2 P * (g + 1) * PBL_KR + pK1 P * 2 ^ (15 - l) + (pN P + pM P) * f * PBL_KR + pq P k * PBL_KR).
 
Definition pbl_share_dist (n : Z) (P : pbl_prices) (d l f g : Z) : Z :=
  pbl_hshare n l g + f * (pbl_mun n * 3072 * (5 - l) + 60 * pv P (l + dextra d)) * PBL_KR.
Definition pbl_price_dist (P : pbl_prices) (d l f g : Z) : Z :=
  60 * (pP3 P * (g + 1) * PBL_KR + pK2 P * 2 ^ (15 - l) - pM P * f * PBL_KR + pr P d * PBL_KR).
 
Definition pbl_share_pad (n g : Z) : Z := pbl_hshare n 1 g.
Definition pbl_price_pad (P : pbl_prices) (g : Z) : Z := 60 * (pP3 P * (g + 1) * PBL_KR + pK2 P * 2 ^ 14).



Definition zpos (x : Z) : Z := Z.max 0 x.
Definition pbl_total (n : Z) (P : pbl_prices) : Z :=
  (20 - pbl_mun n) * 1024 * 3 * PBL_CH * PBL_KR
  + 60 * (257 * pP1 P + zpos (29 * pP2 P) + Z.max (2 * pP3 P) (30 * pP3 P) + (n - 1) * zpos (pN P) + pE P
          + zsum (map (fun k => zpos (pq P k)) (ziota 257 29)) + zsum (map (fun d => zpos (pr P d)) (ziota 0 30))) * PBL_KR
  + 60 * (pK1 P + pK2 P) * 2 ^ 15.



Definition P6_codes (n : Z) (cap : Z -> Z) (H : Z) (P : pbl_prices) : Prop :=
  (forall l f g, 1 <= l <= 15 -> 1 <= f <= cap l -> 0 <= g <= 255 -> pbl_share_lit n l f g <= pbl_price_lit P l f g)
  /\ (forall l g, 1 <= l <= 15 -> 1 <= cap l -> 0 <= g <= 256 -> pbl_share_eob n l g <= pbl_price_eob P l g)
  /\ (forall k l f g, 257 <= k <= 285 -> 1 <= l <= 15 -> 1 <= f <= cap l -> 0 <= g <= 28 ->
        pbl_share_len n P k l f g <= pbl_price_len P k l f g)
  /\ (forall d l f g, 0 <= d <= 29 -> 1 <= l <= 15 -> 1 <= f <= cap l -> 0 <= g <= 29 ->
        pbl_share_dist n P d l f g <= pbl_price_dist P d l f g)
  /\ (forall g, 0 <= g <= 2 -> pbl_share_pad n g <= pbl_price_pad P g)
  /\ (forall a b, 0 <= a <= H + 5 -> 0 <= b <= H + 13 -> 1024 * zpos (a + b - 24) <= pu P a + pv P b)
  /\ pbl_total n P <= (8 * n - 12) * PBL_K.

 
 
 
Section PBLB.
  Variable syms : list (Z * Z).
  Variable s : deflate_state.
  Variable buf : option Z.
  Variables len last : Z.
  Hypothesis FB : FBS syms s buf len last.
  Variables fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh : deflate_state.
  Hypothesis EfY1 : fY1 = build_tree (fs0 s) TL.
  Hypothesis EfY2 : fY2 = build_tree fY1 TD.
  Hypothesis EfY3 : fY3 = scan_tree fY2 TL (ds_l_max_code fY2).
  Hypothesis EfY4 : fY4 = scan_tree fY3 TD (ds_d_max_code fY3).
  Hypothesis EfY5 : fY5 = build_tree fY4 TB.
  Hypothesis EfY6 : fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)).
  Hypothesis EfX7 : fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3.
  Hypothesis EfXh : fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1).
  Local Set Warnings "-notation-for-abbreviation".
  Local Notation LS := (LS s).

   
  Definition THDRb : Z := vsize fXh - vsize fX7.

  

  Definition P2_hclen : Prop := (LS = 128 \/ LS = 256) -> fmb fY5 + 1 <= 18.

   
  Definition P3_blcost : Prop := (LS = 128 \/ LS = 256) ->
    wsum (fun y => Len fY5 TB y) (ds_bl_tree_fc fY4) <= wsum (pbl_R LS) (ds_bl_tree_fc fY4) + 18.

  

  Definition P4_split : Prop := (LS = 128 \/ LS = 256) ->
    3 * wsum (fun y => pbl_R LS y + blx y) (ds_bl_tree_fc fY4)
    <= hsplit3 (pbl_R LS) (Len fY5 TL) (bt_mc s TL) + hsplit3 (pbl_R LS) (Len fY5 TD) (bt_mc s TD).

   
  Definition Ssav : Z :=
    zsum (map (fun c => arr_get (tree_fc s TL) c * (stat_lenL c - Len fY5 TL c)) (ziota 0 286))
    + zsum (map (fun d => arr_get (tree_fc s TD) d * (5 - Len fY5 TD d)) (ziota 0 30)).

   
  Definition P1_sav : Prop := ds_opt_len fY6 < ds_static_len fY6 -> THDRb < Ssav.

  

  Definition msplit (U V : Z -> Z) (x : Z * Z) : Z :=
    let '(dist, lc) := x in
    if dist =? 0 then 0
    else U (Len fXh TL (arr_get length_code_a lc + 257) + arr_get extra_lbits_a (arr_get length_code_a lc))
         + V (Len fXh TD (d_code (dist - 1)) + arr_get extra_dbits_a (d_code (dist - 1))).

  

  Definition P5_xsplit : Prop := forall (D H : Z) (U V : Z -> Z), 0 <= D -> 0 <= H <= 15 ->
    (forall x, In x syms -> fst x = 0 -> Len fXh TL (snd x) <= 24) ->
    (forall x, In x syms -> fst x <> 0 ->
       0 <= Len fXh TL (arr_get length_code_a (snd x) + 257) <= H /\ 0 <= Len fXh TD (d_code (fst x - 1)) <= H) ->
    (forall a b, 0 <= a <= H + 5 -> 0 <= b <= H + 13 -> D * zpos (a + b - 24) <= U a + V b) ->
    D * excess (dyncost fXh) syms <= csum (msplit U V) syms.

   
  Definition P7_need : Prop := (LS = 128 \/ LS = 256) -> ds_opt_len fY6 < ds_static_len fY6 ->
    vsize fXh + excess (dyncost fXh) syms <= 8 * LS + 7.
End PBLB.



Definition NEED_PRE (syms : list (Z * Z)) (s : deflate_state) (buf : option Z) (len last : Z)
    (fY1 fY2 fY3 fY4 fY5 : deflate_state) : Prop :=
  FBS syms s buf len last /\ fY1 = build_tree (fs0 s) TL /\ fY2 = build_tree fY1 TD
  /\ fY3 = scan_tree fY2 TL (ds_l_max_code fY2) /\ fY4 = scan_tree fY3 TD (ds_d_max_code fY3) /\ fY5 = build_tree fY4 TB.
 
Definition P2_obl : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> P2_hclen s fY5.
 
Definition P3_obl : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> P3_blcost s fY4 fY5.
 
Definition P4_obl : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> P4_split s fY4 fY5.
