(** * ZL2.I3bFastD — one fast trip, S5 vs RT, with the distance it uses (pc-inflate,           ;        I3b
      link 2). NEW.

    BridgeW/Infl/IFastTrip with one more conjunct, right after each trip equation: the zmodel's [f_dist] after a fast
    trip is the distance RT's body decodes (ZL2/I3bRtW's [if_body_d] / [if_dolen_d] / [if_dodist_d]) when the trip
    is a match, and is unchanged otherwise (a literal, an end of block). The proofs are IFastTrip's, level for level,
    with the RT-side cut ([dd_lvl] / [dl_lvl] / [dl_dist], equal by computation to I3bRtW's) unfolded beside RT's
    own ([rd_lvl] / [rl_lvl] / [rl_dist]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.ZBitsIn plain_halts.Spec.PngModel.InflateFast plain_halts.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeW.Infl Require Import IInv IFastKit IFastTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require I3bRtW I3bS1W I3bLoopW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Z5Fast.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW expanded *)
(* kitfix4 alias stage: Module LW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bLoopW expanded *)
(* kitfix4 alias stage: Module Z5F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2.Z5Fast expanded *)

(** ** RT's distance cut, level by level *)

Definition dd_lvl (k : nat) (c : RIF.IfCtx) (s1 : RIF.IfSt) (h : RBa.Code) : option Z :=
  if negb (Z.eqb (Z.land (RBa.c_op h) 16) 0)
  then Some (RBa.c_val h + RIF.if_low (Z.land (RBa.c_op h) 15) (rd_load2 c (Z.land (RBa.c_op h) 15) s1))
  else if Z.eqb (Z.land (RBa.c_op h) 64) 0
  then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dodist_d k c s1 (RIF.f_dcode c (RBa.c_val h + RIF.if_low (RBa.c_op h) s1))
  else None.

Lemma fd_S : forall k c s h, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dodist_d (S k) c s h = dd_lvl k c (RIF.if_drop (RBa.c_bits h) s) h.
Proof. reflexivity. Qed.

Definition dl_dist (c : RIF.IfCtx) (s2 : RIF.IfSt) : option Z :=
  let s3 := RIF.if_refill15 c s2 in
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dodist_d RIF.tbl_fuel c s3 (RIF.f_dcode c (Z.land (RIF.f_hold s3) (RIF.f_dmask c))).

Definition dl_lvl (k : nat) (c : RIF.IfCtx) (s1 : RIF.IfSt) (h : RBa.Code) : option Z :=
  if Z.eqb (RBa.c_op h) 0 then None
  else if negb (Z.eqb (Z.land (RBa.c_op h) 16) 0) then dl_dist c (snd (rl_ext c h s1))
  else if Z.eqb (Z.land (RBa.c_op h) 64) 0
  then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d k c s1 (RIF.f_lcode c (RBa.c_val h + RIF.if_low (RBa.c_op h) s1))
  else None.

Lemma fl_S : forall k c s h, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d (S k) c s h = dl_lvl k c (RIF.if_drop (RBa.c_bits h) s) h.
Proof.
  intros k c s h. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d]. unfold dl_lvl, dl_dist, rl_ext. cbv beta zeta.
  destruct (Z.eqb (RBa.c_op h) 0); [reflexivity|].
  destruct (negb (Z.eqb (Z.land (RBa.c_op h) 16) 0)); [|reflexivity].
  destruct (Z.eqb (Z.land (RBa.c_op h) 15) 0); reflexivity.
Qed.

Lemma fbody_d_eq : forall c s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d RIF.tbl_fuel c (RIF.if_refill15 c s)
      (RIF.f_lcode c (Z.land (RIF.f_hold (RIF.if_refill15 c s)) (RIF.f_lmask c))).
Proof. reflexivity. Qed.

Section TripD.
Variables (x : IF.ffx) (c : RIF.IfCtx) (sS : IS.inflate_state) (N : Z).
Hypothesis X : xrel x c sS N.

Lemma ft_dist_tailD : forall len f s D,
  frel N f s -> rng s -> IF.f_dist f = D -> IF.f_len f = len -> 1 <= D <= 32768 -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N ->
  match rd_tail c len s D with
  | RIF.BodyOk s' => exists f', sd_tail x f = IF.FCont f' /\ IF.f_dist f' = D /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True
  end.
Proof.
  intros len f s D F R HD HL HDr HLr Hout.
  pose proof (rg_out _ R) as Ro. pose proof (xr_Nlt _ _ _ _ X) as HN.
  unfold rd_tail, sd_tail. cbv zeta.
  rewrite (xr_fbeg _ _ _ _ X), (xr_beg _ _ _ _ X), (fr_out _ _ _ F), HD, !Z.sub_0_r.
  rewrite (wrap32_id (RIF.f_out s)) by lia. rewrite (RBa.u32_id (RIF.f_out s)) by lia.
  destruct (Z.ltb_spec (RIF.f_out s) D) as [Hw|Hw].
  - unfold rd_win. cbv zeta. rewrite (xr_whave _ _ _ _ X), (xr_sane _ _ _ _ X).
    rewrite (RBa.u32_id (D - RIF.f_out s)) by lia.
    replace (0 <? D - RIF.f_out s) with true by (symmetry; apply Z.ltb_lt; lia).
    exact I.
  - destruct (Z_lt_le_dec len 3) as [Hl3|Hl3].
    + rewrite fk_copydirect_none by lia. exact I.
    + rewrite fk_copydirect_ok by lia. cbv beta iota.
      eexists. split; [reflexivity|].
      split; [rewrite I3bS1W.fdist_copy_tail, I3bS1W.fdist_copy_do3; exact HD|].
      rewrite fk_copy_s5 by (cbn [IF.f_len IF.fset_from]; lia).
      change (IF.f_len (IF.fset_from f ?v)) with (IF.f_len f). rewrite HL.
      destruct (fk_cpn x c (Z.to_nat len) N (IF.fset_from f (IF.FOut (RIF.f_out s - D))) s
                  (RIF.f_out s - D) (fk_set_from N f s _ F) eq_refl ltac:(lia) ltac:(lia))
        as [Fc _].
      pose proof (RIF.if_copyn_out (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as Co.
      pose proof (RIF.if_copyn_in (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as Ci.
      destruct (RIF.if_copyn_bits (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as [Cb Ch].
      destruct R as [Rb Rh Ri _].
      conjs.
      * apply fk_set_len. exact Fc.
      * constructor; [rewrite Cb; exact Rb | rewrite Cb, Ch; exact Rh | rewrite Ci; exact Ri | lia].
      * unfold Q. rewrite Ci, Cb. reflexivity.
      * lia.
Qed.

Lemma ft_dist_baseD : forall len f s h,
  frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 -> RIF.f_out s + 258 <= N ->
  dent h -> Z.land (RBa.c_op h) 16 <> 0 ->
  match rd_base c len s h with
  | RIF.BodyOk s' => exists f', sd_base x (RBa.code_enc h) f = IF.FCont f'
                     /\ IF.f_dist f' = RBa.c_val h + RIF.if_low (Z.land (RBa.c_op h) 15)
                                                       (rd_load2 c (Z.land (RBa.c_op h) 15) s)
                     /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s + Z.land (RBa.c_op h) 15 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros len f s h F R HL HLr Hout Hd H16.
  destruct Hd as (Hr & Hop0 & Hbase & _). destruct (Hbase H16) as (He13 & Hv1 & Hv2).
  pose proof Hr as (Hro & Hrb & Hrv).
  assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
  unfold rd_base, sd_base. cbv zeta.
  rewrite (fk_code_val h Hr), (fk_code_op h Hr).
  set (e := Z.land (RBa.c_op h) 15) in *.
  destruct (ft_load2 x c sS N X e (IF.fset_dist f (RBa.c_val h)) s (fk_set_dist N f s _ F) R ltac:(lia))
    as (F2 & R2 & B2 & Q2 & O2 & D2 & L2).
  cbn [IF.f_dist IF.f_len IF.fset_dist] in D2, L2.
  remember (rd_load2 c e s) as s2 eqn:Es2.
  remember (sd_load2 x e (IF.fset_dist f (RBa.c_val h))) as f2 eqn:Ef2.
  rewrite D2, (fr_hold _ _ _ F2), fk_zmask by lia. rewrite fk_low_wrap32 by lia.
  unfold RIF.if_low.
  pose proof (fk_low_range (RIF.f_hold s2) e ltac:(lia)) as Hlow.
  rewrite (wrap32_id (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))) by lia.
  destruct (fk_drop_rng e s2 R2 ltac:(lia)) as (R3 & B3 & Q3).
  pose proof (ft_dist_tailD len (IF.fdrop (IF.fset_dist f2 (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))) e)
                (RIF.if_drop e s2) (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))
                (fk_drop N _ _ e (fk_set_dist N f2 s2 _ F2)) R3 eq_refl ltac:(cbn; lia)
                ltac:(lia) HLr ltac:(cbn [RIF.if_drop RIF.f_out]; lia)) as T.
  destruct (rd_tail c len (RIF.if_drop e s2) _) as [s'|s'|s' m|]; try exact I.
  destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
  conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
  cbn [RIF.if_drop RIF.f_out] in O'. lia.
Qed.

Lemma ft_dist_leafD : forall k k' len f s h, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N -> dent h -> tsub KDists (RBa.c_op h) = false -> RBa.c_bits h <= RIF.f_bits s ->
  match RIF.if_dodist (S k) c len s h with
  | RIF.BodyOk s' => exists f', IF.dodist (S k') x sS (RBa.code_enc h) f = IF.FCont f'
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dodist_d (S k) c s h = Some (IF.f_dist f') /\ frel N f' s'
       /\ rng s' /\ Q s + RBa.c_bits h <= Q s' <= Q s + RBa.c_bits h + 13 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros k k' len f s h F R HL HLr Hout Hd Hts Hcb.
  pose proof Hd as (Hr & Hop0 & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rd_S, fk_sd_S, fd_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
  destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
  remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
  unfold rd_lvl, sd_lvl, dd_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (Z.land (RBa.c_op h) 16) 0) as [E16|E16]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (RBa.c_op h) 64) 0) as [E64|E64].
    + exfalso. specialize (Hch E16 E64). unfold tsub in Hts. rewrite Hch in Hts. discriminate.
    + exact I.
  - destruct (Hbase E16) as (He13 & _ & _).
    assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
    pose proof (ft_dist_baseD len f1 s1 h F1 R1 ltac:(rewrite Ef1; exact HL) HLr
                  ltac:(rewrite Es1; exact Hout) Hd E16) as T.
    destruct (rd_base c len s1 h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
    + rewrite Df'. reflexivity.
    + rewrite O', Es1. reflexivity.
Qed.

Lemma ft_dist_rootD : forall len f s i, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N -> 15 <= RIF.f_bits s -> 0 <= i < 2 ^ IS.is_distbits sS ->
  match RIF.if_dodist RIF.tbl_fuel c len s (RIF.f_dcode c i) with
  | RIF.BodyOk s' => exists f', IF.dodist 4 x sS (RBa.code_enc (RIF.f_dcode c i)) f = IF.FCont f'
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dodist_d RIF.tbl_fuel c s (RIF.f_dcode c i) = Some (IF.f_dist f')
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 28 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros len f s i F R HL HLr Hout H15 Hi.
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & Hk & Hb & Hsub).
  cbn [kent] in Hk.
  set (h := RIF.f_dcode c i) in *.
  pose proof (proj1 Hk) as Hr. pose proof Hr as (Hro & Hrb & Hrv).
  unfold RIF.tbl_fuel.
  destruct (tsub KDists (RBa.c_op h)) eqn:Ets.
  - destruct (Hsub eq_refl) as (Hb2 & Ho1 & Ho2 & Hy).
    rewrite fk_rd_S, fk_sd_S, fd_S, (fk_code_bits h Hr).
    pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
    destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
    remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
    remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
    unfold rd_lvl, sd_lvl, dd_lvl. rewrite (fk_code_op h Hr), (fk_code_val h Hr).
    unfold tsub in Ets. apply Z.eqb_eq in Ets. destruct (fk_l240 _ Ets) as (H16 & _ & H64).
    rewrite H16, H64. cbn [negb Z.eqb].
    rewrite (fr_hold _ _ _ F1), fk_zmask by lia. unfold RIF.if_low.
    pose proof (fk_low_range (RIF.f_hold s1) (RBa.c_op h) ltac:(lia)) as Hyr.
    set (y := Z.land (RIF.f_hold s1) (Z.shiftl 1 (RBa.c_op h) - 1)) in *.
    destruct (Hy y Hyr) as (Heq2 & Hk2 & Hb3 & Hts2). cbn [kent] in Hk2.
    pose proof (proj1 Hk2) as (Hro2 & Hrb2 & Hrv2).
    rewrite Heq2.
    pose proof (ft_dist_leafD 14 2 len f1 s1 (RIF.f_dcode c (RBa.c_val h + y)) F1 R1
                  ltac:(rewrite Ef1; exact HL) HLr ltac:(rewrite Es1; exact Hout) Hk2 Hts2 ltac:(lia)) as T.
    destruct (RIF.if_dodist 15 c len s1 _) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
    rewrite O', Es1. reflexivity.
  - pose proof (ft_dist_leafD 15 3 len f s h F R HL HLr Hout Hk Ets ltac:(lia)) as T.
    destruct (RIF.if_dodist 16 c len s h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
Qed.

Lemma ft_len_distD : forall len f s, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N ->
  match rl_dist c len s with
  | RIF.BodyOk s' => exists f', sl_dist x sS f = IF.FCont f' /\ dl_dist c s = Some (IF.f_dist f')
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 28 /\ RIF.f_out s' = RIF.f_out s + len
  | RIF.BodyEob _ => False
  | _ => True end.
Proof.
  intros len f s F R HL HLr Hout.
  unfold rl_dist, sl_dist, dl_dist. cbv zeta.
  destruct (ft_refill x c sS N X f s F R) as (F3 & R3 & B3 & Q3 & O3 & L3).
  remember (RIF.if_refill15 c s) as s3 eqn:Es3. remember (IF.fpull2_if x f) as f3 eqn:Ef3.
  rewrite (fr_hold _ _ _ F3), (xr_dmask _ _ _ _ X), (xr_fdmask _ _ _ _ X).
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  set (i := Z.land (RIF.f_hold s3) (Z.shiftl 1 (IS.is_distbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ IS.is_distbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_dist_rootD len f3 s3 i F3 R3 ltac:(rewrite L3; exact HL) HLr
                ltac:(rewrite O3; exact Hout) B3 Hi) as T.
  pose proof (fk_dodist_not_eob RIF.tbl_fuel c len s3 (RIF.f_dcode c i)) as NE.
  destruct (RIF.if_dodist RIF.tbl_fuel c len s3 (RIF.f_dcode c i)) as [s'|s'|s' m|]; try exact I.
  - destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
  - exact (NE s' eq_refl).
Qed.

(** The distance a length-table trip's result carries: RT's cut, or unchanged when the cut is None. *)
Definition DL (od : option Z) (f f' : IF.ffs) : Prop :=
  match od with Some d => IF.f_dist f' = d | None => IF.f_dist f' = IF.f_dist f end.

Lemma ft_len_leafD : forall k k' f s h, frel N f s -> rng s -> RIF.f_out s + 258 <= N ->
  lent h -> tsub KLens (RBa.c_op h) = false -> RBa.c_bits h <= RIF.f_bits s ->
  match RIF.if_dolen (S k) c s h with
  | RIF.BodyOk s' => exists f', IF.dolen (S k') x sS (RBa.code_enc h) f = IF.FCont f'
       /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d (S k) c s h) f f' /\ frel N f' s'
       /\ rng s' /\ Q s + RBa.c_bits h <= Q s' <= Q s + RBa.c_bits h + 33
       /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.dolen (S k') x sS (RBa.code_enc h) f = IF.FBreak f' IS.TYPE None
       /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d (S k) c s h) f f'
       /\ frel N f' s' /\ rng s' /\ Q s' = Q s + RBa.c_bits h /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof.
  intros k k' f s h F R Hout Hl Hts Hcb.
  pose proof Hl as (Hr & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rl_S, fk_sl_S, fl_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
  destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  assert (O1 : RIF.f_out (RIF.if_drop (RBa.c_bits h) s) = RIF.f_out s) by reflexivity.
  assert (Dd1 : IF.f_dist (IF.fdrop f (RBa.c_bits h)) = IF.f_dist f) by reflexivity.
  remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
  remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
  pose proof (rg_out _ R1) as Ro1.
  unfold rl_lvl, sl_lvl, dl_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (RBa.c_op h) 0) as [E0|E0]; cbv beta iota.
  - unfold sl_lit. cbv zeta. rewrite (fk_code_val h Hr).
    eexists. split; [reflexivity|].
    split; [cbn [DL]; rewrite <- Dd1; reflexivity|].
    change (IF.f_out (IF.fset_ob ?g ?v)) with (IF.f_out g). rewrite fk_wrap8_u8.
    destruct R1 as [Rb1 Rh1 Ri1 _].
    conjs.
    + apply fk_put; [exact F1|lia].
    + constructor; cbn [RIF.if_put RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits]; first [exact Rb1 | exact Rh1 | exact Ri1 | lia].
    + unfold Q in *. cbn [RIF.if_put RIF.f_in RIF.f_bits]. lia.
    + unfold Q in *. cbn [RIF.if_put RIF.f_in RIF.f_bits]. lia.
    + cbn [RIF.if_put RIF.f_out]. lia.
    + cbn [RIF.if_put RIF.f_out]. lia.
  - destruct (Z.eqb_spec (Z.land (RBa.c_op h) 16) 0) as [E16|E16]; cbn [negb].
    + destruct (Z.eqb_spec (Z.land (RBa.c_op h) 64) 0) as [E64|E64].
      * exfalso. specialize (Hch E0 E16 E64). unfold tsub in Hts.
        rewrite (proj2 (Z.eqb_neq _ _) E0), Hch in Hts. discriminate.
      * destruct (Z.eqb_spec (Z.land (RBa.c_op h) 32) 0) as [E32|E32]; cbn [negb].
        -- exact I.
        -- eexists. split; [reflexivity|].
           split; [cbn [DL]; rewrite <- Dd1; reflexivity|].
           conjs; try first [exact F1 | exact R1 | lia].
    + destruct (ft_len_ext x c sS N X f1 s1 h F1 R1 Hl E16) as (F2 & R2 & L2 & HL2 & Q2 & O2).
      destruct (rl_ext c h s1) as [L s2] eqn:Ee. cbn [fst snd] in F2, R2, L2, HL2, Q2, O2 |- *.
      cbv beta iota.
      remember (sl_ext x (RBa.code_enc h) f1) as f2 eqn:Ef2.
      destruct (Hbase E16) as (He5 & _).
      assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
      pose proof (ft_len_distD L f2 s2 F2 R2 L2 HL2 ltac:(lia)) as T.
      destruct (rl_dist c L s2) as [s'|s'|s' m|]; try exact I; [|destruct T].
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
      conjs; try first [exact Hf' | exact F' | exact R' | lia].
      rewrite Df'. reflexivity.
Qed.

Lemma ft_len_rootD : forall f s i, frel N f s -> rng s -> RIF.f_out s + 258 <= N -> 15 <= RIF.f_bits s ->
  0 <= i < 2 ^ IS.is_lenbits sS ->
  match RIF.if_dolen RIF.tbl_fuel c s (RIF.f_lcode c i) with
  | RIF.BodyOk s' => exists f', IF.dolen 4 x sS (RBa.code_enc (RIF.f_lcode c i)) f = IF.FCont f'
       /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d RIF.tbl_fuel c s (RIF.f_lcode c i)) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.dolen 4 x sS (RBa.code_enc (RIF.f_lcode c i)) f = IF.FBreak f' IS.TYPE None
       /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d RIF.tbl_fuel c s (RIF.f_lcode c i)) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof.
  intros f s i F R Hout H15 Hi.
  pose proof (proj1 (xr_lview _ _ _ _ X)) as Hroot.
  destruct (fk_view_at _ _ _ _ i (xr_lview _ _ _ _ X) (xr_lx _ _ _ _ X) Hi) as (Heq & Hk & Hb & Hsub).
  cbn [kent] in Hk.
  set (h := RIF.f_lcode c i) in *.
  pose proof (proj1 Hk) as Hr. pose proof Hr as (Hro & Hrb & Hrv).
  unfold RIF.tbl_fuel.
  destruct (tsub KLens (RBa.c_op h)) eqn:Ets.
  - destruct (Hsub eq_refl) as (Hb2 & Ho1 & Ho2 & Hy).
    rewrite fk_rl_S, fk_sl_S, fl_S, (fk_code_bits h Hr).
    pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
    destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
    assert (O1 : RIF.f_out (RIF.if_drop (RBa.c_bits h) s) = RIF.f_out s) by reflexivity.
    assert (Dd1 : IF.f_dist (IF.fdrop f (RBa.c_bits h)) = IF.f_dist f) by reflexivity.
    remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
    remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
    unfold rl_lvl, sl_lvl, dl_lvl. rewrite (fk_code_op h Hr), (fk_code_val h Hr).
    unfold tsub in Ets. apply andb_prop in Ets as [Ets1 Ets2].
    apply Z.eqb_eq in Ets2. destruct (fk_l240 _ Ets2) as (H16 & _ & H64).
    rewrite H16, H64. destruct (RBa.c_op h =? 0); [discriminate|]. cbn [negb Z.eqb].
    rewrite (fr_hold _ _ _ F1), fk_zmask by lia. unfold RIF.if_low.
    pose proof (fk_low_range (RIF.f_hold s1) (RBa.c_op h) ltac:(lia)) as Hyr.
    set (y := Z.land (RIF.f_hold s1) (Z.shiftl 1 (RBa.c_op h) - 1)) in *.
    destruct (Hy y Hyr) as (Heq2 & Hk2 & Hb3 & Hts2). cbn [kent] in Hk2.
    pose proof (proj1 Hk2) as (Hro2 & Hrb2 & Hrv2).
    rewrite Heq2.
    pose proof (ft_len_leafD 14 2 f1 s1 (RIF.f_lcode c (RBa.c_val h + y)) F1 R1
                  ltac:(rewrite O1; exact Hout) Hk2 Hts2 ltac:(lia)) as T.
    destruct (RIF.if_dolen 15 c s1 _) as [s'|s'|s' m|]; try exact I;
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
      (conjs; try first [exact Hf' | exact F' | exact R' | lia];
       destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d 15 c s1 _); cbn [DL] in Df' |- *; [exact Df' | rewrite Df'; exact Dd1]).
  - pose proof (ft_len_leafD 15 3 f s h F R Hout Hk Ets ltac:(lia)) as T.
    destruct (RIF.if_dolen 16 c s h) as [s'|s'|s' m|]; try exact I;
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
      conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
Qed.

(** One trip, with its distance. *)
Lemma ft_tripD : forall f s, frel N f s -> rng s -> RIF.f_out s + 258 <= N ->
  match RIF.if_body c s with
  | RIF.BodyOk s' => exists f', IF.fast_trip x sS f = IF.FCont f' /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s) f f'
       /\ frel N f' s' /\ rng s'
       /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.fast_trip x sS f = IF.FBreak f' IS.TYPE None /\ DL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof using x c sS N X.
  intros f s F R Hout.
  rewrite fk_body_eq, fk_trip_eq, fbody_d_eq.
  destruct (ft_refill x c sS N X f s F R) as (F0 & R0 & B0 & Q0 & O0 & _).
  assert (Dd0 : IF.f_dist (IF.fpull2_if x f) = IF.f_dist f).
  { unfold IF.fpull2_if. destruct (IF.f_bits f <? 15); reflexivity. }
  remember (RIF.if_refill15 c s) as s0 eqn:Es0. remember (IF.fpull2_if x f) as f0 eqn:Ef0.
  rewrite (fr_hold _ _ _ F0), (xr_lmask _ _ _ _ X), (xr_flmask _ _ _ _ X).
  pose proof (proj1 (xr_lview _ _ _ _ X)) as Hroot.
  set (i := Z.land (RIF.f_hold s0) (Z.shiftl 1 (IS.is_lenbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ IS.is_lenbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_lview _ _ _ _ X) (xr_lx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_len_rootD f0 s0 i F0 R0 ltac:(lia) B0 Hi) as T.
  destruct (RIF.if_dolen RIF.tbl_fuel c s0 (RIF.f_lcode c i)) as [s'|s'|s' m|]; try exact I;
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
    (conjs; try first [exact Hf' | exact F' | exact R' | lia];
     destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_dolen_d RIF.tbl_fuel c s0 (RIF.f_lcode c i)); cbn [DL] in Df' |- *;
       [exact Df' | rewrite Df'; exact Dd0]).
Qed.

End TripD.

(** ** The fast loop: every trip the zmodel's loop takes uses a distance at most W *)

Lemma LoopDist_eq : forall W x s n f, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bLoopW.LoopDist W x s n f
  = (IF.f_dist (I3bS1W.fres1 (IF.fast_trip x s f)) <= W
     /\ match n with
        | O => True
        | S n' => match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2.Z5Fast.fbody x s f with inl f' => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bLoopW.LoopDist W x s n' f' | inr _ => True end
        end).
Proof. intros W x s [|n] f; reflexivity. Qed.

Section LoopD.
Variables (x : IF.ffx) (c : RIF.IfCtx) (sS : IS.inflate_state) (N : Z) (W : Z).
Hypothesis X : xrel x c sS N.

(** RT's loop from [s] ends at a guard stop or an end of block, and every body trip it makes from a state its
    fall-through trips reach decodes at most W ([I3bRtW.FastW]'s premise). Then the zmodel's loop, started related,
    keeps every trip's distance at most W. *)
Lemma fl_loopD : forall k f s r, frel N f s -> rng s -> RIF.f_in s < RIF.f_last c -> RIF.f_out s < RIF.f_end c ->
  IF.f_dist f <= W ->
  (forall j s1 d, RIF.if_iter j c s = Some s1 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s1 = Some d -> d <= W) ->
  RIF.if_loop k c s = Some r -> match r with RIF.IfStop _ | RIF.IfEob _ => True | _ => False end ->
  forall n, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bLoopW.LoopDist W x sS n f.
Proof.
  induction k as [|k IH]; intros f s r F R Hin Hout HD HW Hl Hr n; [discriminate Hl|].
  pose proof (xr_N _ _ _ _ X) as HN.
  rewrite RIF.if_loop_S, RIF.if_step_unfold in Hl.
  pose proof (ft_tripD x c sS N X f s F R ltac:(lia)) as T.
  destruct (RIF.if_body c s) as [s1|s1|s1 m|] eqn:Eb.
  - destruct T as (f1 & Hf1 & D1 & F1 & R1 & Q1 & O1).
    assert (HD1 : IF.f_dist f1 <= W).
    { revert D1. unfold DL. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s) as [d|] eqn:Ed; intros D1; rewrite D1;
        [exact (HW O s d eq_refl Ed) | exact HD]. }
    rewrite LoopDist_eq. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2.Z5Fast.fbody. rewrite Hf1. cbn [I3bS1W.fres1].
    split; [exact HD1|].
    destruct n as [|n]; [exact I|].
    rewrite (fr_in _ _ _ F1), (fr_out _ _ _ F1), (xr_last _ _ _ _ X), (xr_end _ _ _ _ X).
    unfold RIF.if_guard in Hl.
    destruct (Z.ltb_spec (RIF.f_in s1) (RIF.f_last c)) as [G1|G1];
      destruct (Z.ltb_spec (RIF.f_out s1) (RIF.f_end c)) as [G2|G2]; cbn [andb] in Hl |- *; try exact I.
    apply (IH f1 s1 r F1 R1 G1 G2 HD1); [|exact Hl|exact Hr].
    intros j s2 d Ej Ed. apply (HW (S j) s2 d); [|exact Ed].
    rewrite RIF.if_iter_S, RIF.if_step_unfold, Eb. unfold RIF.if_guard.
    rewrite (proj2 (Z.ltb_lt _ _) G1), (proj2 (Z.ltb_lt _ _) G2). exact Ej.
  - destruct T as (f1 & Hf1 & D1 & F1 & R1 & Q1 & O1).
    assert (HD1 : IF.f_dist f1 <= W).
    { revert D1. unfold DL. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I3bRtW.if_body_d c s) as [d|] eqn:Ed; intros D1; rewrite D1;
        [exact (HW O s d eq_refl Ed) | exact HD]. }
    rewrite LoopDist_eq. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2.Z5Fast.fbody. rewrite Hf1. cbn [I3bS1W.fres1].
    split; [exact HD1|].
    destruct n; exact I.
  - injection Hl as <-. exfalso. exact Hr.
  - injection Hl as <-. exfalso. exact Hr.
Qed.

End LoopD.
