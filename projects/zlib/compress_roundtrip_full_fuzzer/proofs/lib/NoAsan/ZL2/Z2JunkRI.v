(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2JunkRI — the junk relation of               's M1 (pilot/ovl/m1/ZL2/RtMFoS.v: RI with RI_init,
    RI_noask, RI_ask, RI_cnt) (pc-inflate,           ;       ). DRAFT r0.

    [RIJ s1 s2 := RJ s2 s1]: Z2Junk's relation with the zero-junk reference first. RtMFoS's definitions (iask, ic_at,
    its section-local ic_ref, ic_obs, ic_st) are copied here word for word at a general ptr ([iaskJ] ...), so each
    hypothesis is one [exact] at the instance.
    - [zstep_noask]: when the call asks no window, zstep does not read the grant.
    - [RI_noaskJ]: Z2Junk.zstep_rj at no grant, the window block kept.
    - [RI_askJ]: Z2Junk2.zstep_rj2 at the two grants; the window block added with the asked size.
    - [RIW s1 s2 := RIJ s1 s2 /\ Z2WbAsk.WBQ (ii_x s1)]: the relation RtMFoS takes. WBQ (window bits 0 to 15 or mode
      BAD, and wsize 0 while no window block) holds at the fresh handle and is kept by every call
      (Z2WbAsk.inflate_p_wbq); at an asking call it bounds the size asked by 1 to 32768 (Z2WbAsk.ask_bound).
      [RI_initW], [RI_noaskW], [RI_askW], [RI_cntW] are RtMFoS's four hypotheses at [RI := RIW]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqHarness Core.ZlibSpec.zmodel.InflateWinLenR Core.ZlibSpec.zmodel.InflatePHead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealSL Core.GzI.IJunkRS
  Core.GzI.IRepSK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I4bRun
  NoAsan.ZL2.Z2Junk NoAsan.ZL2.Z2Junk2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.Z2WbAsk Core.ZL2.I3Junk.
Import ListNotations.
Local Open Scope Z_scope.

Section RI.
Context {ptr : Type}.
Variable p0 : ptr.

Definition RIJ (s1 s2 : istate ptr) : Prop := RJ s2 s1.

(** RtMFoS's definitions, at a general ptr *)
Definition iaskJ (i : istate ptr) (inb : list Z) (ao fl : Z) : option Z :=
  if negb (izc_ok inb ao) then None
  else match ii_w i with
       | Some _ => None
       | None => snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)
       end.
Definition ic_atJ (i : istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z)) (fl : Z)
    : Z * istate ptr * Z * list Z :=
  let '(i1, used, outb, rc, _) := zstep ivar_ref i inb ao a fl in (rc, i1, used, outb).
Definition ic_refJ (s : istate ptr) (inb : list Z) (ao fl : Z) : Z * istate ptr * Z * list Z :=
  let '(i1, used, outb, rc, _) := zstep ivar_ref s inb ao (Some (p0, [])) fl in (rc, i1, used, outb).
Definition ic_obsJ (a : Z * istate ptr * Z * list Z) : Z * Z * list Z :=
  (fst (fst (fst a)), snd (fst a), snd a).
Definition ic_stJ (a : Z * istate ptr * Z * list Z) : istate ptr := snd (fst (fst a)).

Lemma zstep_noask : forall (i : istate ptr) inb ao a fl, iaskJ i inb ao fl = None ->
  zstep ivar_ref i inb ao a fl = zstep ivar_ref i inb ao None fl.
Proof.
  intros i inb ao a fl H. unfold iaskJ in H. unfold zstep.
  destruct (izc_ok inb ao) eqn:EK; try rewrite EK in H; cbn [negb] in H |- *; [|reflexivity].
  cbv zeta. destruct (ii_w i) eqn:EW; [reflexivity|]. try rewrite EW in H. rewrite H. reflexivity.
Qed.

(** RJ states ask alike. *)
Lemma rj_ask : forall (i1 i2 : istate ptr) inb ao fl, RJ i1 i2 -> iaskJ i1 inb ao fl = iaskJ i2 inb ao fl.
Proof.
  intros i1 i2 inb ao fl HJ. pose proof HJ as (SM & Q & ZE & ZS & HW). pose proof SM as (U & W & B & X).
  unfold iaskJ. destruct (izc_ok inb ao) eqn:EK; cbn [negb]; [|reflexivity].
  assert (HZ : IRealSL.ZCz (izc i1 inb ao)) by (apply IJunkRS.ZCz_of_ok; assumption).
  rewrite (IJunkRS.izc_dt _ _ i1 i2 inb ao ZE).
  pose proof HZ as [ZC N4].
  pose proof (InflateIeqHarness.inflate_p_cong IRealSL.ho_none IRealSL.ho_none 0 (ii_x i1) (ii_x i2) (izc i1 inb ao)
                (zs_data_type (ii_z i2)) fl (fun _ => eq_refl) U ZC W Q) as [ASK _].
  rewrite !IRealSL.hans_none in ASK.
  destruct (ii_w i1) eqn:E1; destruct (ii_w i2) eqn:E2; try reflexivity.
  - exfalso. destruct HW as [_ HW']. specialize (HW' eq_refl). discriminate HW'.
  - exfalso. destruct HW as [HW' _]. specialize (HW' eq_refl). discriminate HW'.
  - exact (eq_sym ASK).
Qed.

(** A call that asks no window keeps the blocks. *)
Lemma zstep_blocks_noask : forall (i : istate ptr) inb ao fl, iaskJ i inb ao fl = None ->
  iblocks (zq_st (zstep ivar_ref i inb ao None fl)) = iblocks i.
Proof.
  intros i inb ao fl H. unfold iaskJ in H. unfold zstep.
  destruct (izc_ok inb ao) eqn:EK; try rewrite EK in H; cbn [negb] in H |- *; [|reflexivity].
  cbv zeta. destruct (ii_w i) as [w|] eqn:EW; try rewrite EW in H.
  - unfold ifin, zq_st, iblocks.
    destruct (fst (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)) as [s' zr] eqn:EF.
    cbn [fst ii_s ii_w ii_x]. rewrite EW.
    pose proof (InflateWinLenR.inflate_p_wl_none ivar_ref (ii_x i) (izc i inb ao) fl) as L.
    rewrite EF in L. cbn [fst] in L. rewrite L. reflexivity.
  - rewrite H. unfold ifin, zq_st, iblocks.
    destruct (fst (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)) as [s' zr].
    cbn [fst ii_s ii_w]. rewrite EW. reflexivity.
Qed.

(** The window a granted call allocates has the asked size. *)
Lemma leave_tail_window : forall fl s c r, is_window (fst (leave_tail fl s c r)) = is_window s.
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) 4 =? 0)
            && negb (wrap32 (ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

Lemma leave_len : forall fl w ans n, snd (inf_leave_p None fl w) = Some n ->
  arr_len (is_window (fst (fst (inf_leave_p (Some ans) fl w)))) = n.
Proof.
  intros fl w [b g] n H. unfold inf_leave_p in *. cbv zeta in *.
  destruct (leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w))); [| discriminate H].
  destruct (is_window_blk (w_s (RESTORE w))); [discriminate H|].
  cbn [snd] in H. injection H as <-. cbn [fst].
  rewrite leave_tail_window, InflateWinLenR.uw_core_len. unfold uw_fresh. cbn [is_window iset_window].
  unfold iarr_u8_of. rewrite arr_len_init. unfold mul32, shl32, wrap32. rewrite Z.mul_1_r.
  rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Lemma leave_tail_wbits : forall fl s c r, is_wbits (fst (leave_tail fl s c r)) = is_wbits s.
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) 4 =? 0)
            && negb (wrap32 (ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

Lemma uw_core_wbits : forall s src e c, is_wbits (uw_core s src e c) = is_wbits s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  destruct (is_wsize s =? 0);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma leave_wbits : forall fl w ans n, snd (inf_leave_p None fl w) = Some n ->
  n = shl32 1 (is_wbits (fst (fst (inf_leave_p (Some ans) fl w)))).
Proof.
  intros fl w [b g] n H. unfold inf_leave_p in *. cbv zeta in *.
  destruct (leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w))); [| discriminate H].
  destruct (is_window_blk (w_s (RESTORE w))); [discriminate H|].
  cbn [snd] in H. injection H as <-. cbn [fst].
  rewrite leave_tail_wbits, uw_core_wbits. unfold uw_fresh. cbn [is_wbits iset_window iset_window_blk].
  unfold mul32, shl32, wrap32. rewrite Z.mul_1_r. rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Lemma ask_wbits : forall iv s zc fl ans n, snd (inflate_p iv None s zc fl) = Some n ->
  n = shl32 1 (is_wbits (fst (fst (inflate_p iv (Some ans) s zc fl)))).
Proof.
  intros iv s zc fl ans n H. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p in H. rewrite Hc in H. discriminate H.
  - rewrite (InflatePHead.inflate_p_entry iv None s zc fl Hc) in H.
    rewrite (InflatePHead.inflate_p_entry iv (Some ans) s zc fl Hc).
    destruct (inf_loop iv fl _) as [[|rc] w']; [exact (leave_wbits fl w' ans n H) | discriminate H].
Qed.

Lemma ask_len : forall iv s zc fl ans n, snd (inflate_p iv None s zc fl) = Some n ->
  arr_len (is_window (fst (fst (inflate_p iv (Some ans) s zc fl)))) = n.
Proof.
  intros iv s zc fl ans n H. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p in H. rewrite Hc in H. discriminate H.
  - rewrite (InflatePHead.inflate_p_entry iv None s zc fl Hc) in H.
    rewrite (InflatePHead.inflate_p_entry iv (Some ans) s zc fl Hc).
    destruct (inf_loop iv fl _) as [[|rc] w']; [exact (leave_len fl w' ans n H) | discriminate H].
Qed.

Lemma zstep_blocks_ask : forall (i : istate ptr) inb ao fl n w wj, iaskJ i inb ao fl = Some n ->
  iblocks (zq_st (zstep ivar_ref i inb ao (Some (w, wj)) fl)) = iblocks i ++ [(w, n)].
Proof.
  intros i inb ao fl n w wj H. unfold iaskJ in H. unfold zstep.
  destruct (izc_ok inb ao) eqn:EK; try rewrite EK in H; cbn [negb] in H |- *; [|discriminate H].
  cbv zeta. destruct (ii_w i) as [w0|] eqn:EW; try rewrite EW in H; [discriminate H|]. rewrite H.
  pose proof (ask_len ivar_ref (ii_x i) (izc i inb ao) fl (IB_WINDOW, jorc wj) n H) as L.
  unfold ifin, zq_st, iblocks.
  destruct (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc wj)) (ii_x i) (izc i inb ao) fl)) as [s' zr] eqn:EF.
  try rewrite EF in L. cbn [fst] in L. cbn [fst ii_s ii_w ii_x]. rewrite EW, L. reflexivity.
Qed.

(** RJ reads the second state's x, z and w only (not its block). *)
Lemma rj_snd : forall (a b c : istate ptr), RJ a b -> ii_x c = ii_x b -> ii_z c = ii_z b -> ii_w c = ii_w b -> RJ a c.
Proof.
  intros a b c H Ex Ez Ew. unfold RJ in *. rewrite Ex, Ez, Ew. exact H.
Qed.

Lemma RI_initJ : forall j (p : ptr) iwb, iwb_ok iwb -> RIJ (iW j p iwb) (iW [] p0 iwb).
Proof.
  intros j p iwb Hk. unfold RIJ.
  apply (rj_snd _ (iW j p0 iwb)); [exact (rj_iW p0 j iwb Hk) | rewrite !I3Junk.iW_x; reflexivity
                                   | rewrite !iW_z; reflexivity | rewrite !iW_w; reflexivity].
Qed.

Lemma RI_noaskJ : forall s1 s2 inb ao fl, RIJ s1 s2 -> iaskJ s1 inb ao fl = None ->
  ic_obsJ (ic_atJ s1 inb ao None fl) = ic_obsJ (ic_refJ s2 inb ao fl)
  /\ RIJ (ic_stJ (ic_atJ s1 inb ao None fl)) (ic_stJ (ic_refJ s2 inb ao fl))
  /\ iblocks (ic_stJ (ic_atJ s1 inb ao None fl)) = iblocks s1.
Proof.
  intros s1 s2 inb ao fl HR HA.
  assert (A2 : iaskJ s2 inb ao fl = None) by (rewrite (rj_ask s2 s1 inb ao fl HR); exact HA).
  pose proof (zstep_blocks_noask s1 inb ao fl HA) as HB.
  pose proof (zstep_rj s2 s1 inb ao None fl HR) as R.
  unfold ic_refJ. rewrite (zstep_noask s2 inb ao (Some (p0, [])) fl A2).
  unfold ic_atJ, ic_obsJ, ic_stJ. unfold zq_st in HB.
  destruct (zstep ivar_ref s2 inb ao None fl) as [[[[j2 u2] o2] c2] m2].
  destruct (zstep ivar_ref s1 inb ao None fl) as [[[[j1 u1] o1] c1] m1].
  unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R, HB |- *. destruct R as [RJ' E].
  injection E as E1 E2 E3. subst u2 o2 c2. split; [reflexivity|]. split; [exact RJ' | exact HB].
Qed.

Lemma RI_askJ : forall s1 s2 inb ao fl n w wj, RIJ s1 s2 -> iaskJ s1 inb ao fl = Some n ->
  ic_obsJ (ic_atJ s1 inb ao (Some (w, wj)) fl) = ic_obsJ (ic_refJ s2 inb ao fl)
  /\ RIJ (ic_stJ (ic_atJ s1 inb ao (Some (w, wj)) fl)) (ic_stJ (ic_refJ s2 inb ao fl))
  /\ iblocks (ic_stJ (ic_atJ s1 inb ao (Some (w, wj)) fl)) = iblocks s1 ++ [(w, n)].
Proof.
  intros s1 s2 inb ao fl n w wj HR HA.
  pose proof (zstep_blocks_ask s1 inb ao fl n w wj HA) as HB.
  pose proof (zstep_rj2 s2 s1 inb ao (Some (p0, [])) (Some (w, wj)) fl HR
                ltac:(split; intros X; discriminate X)) as R.
  unfold ic_refJ, ic_atJ, ic_obsJ, ic_stJ. unfold zq_st in HB.
  destruct (zstep ivar_ref s2 inb ao (Some (p0, [])) fl) as [[[[j2 u2] o2] c2] m2].
  destruct (zstep ivar_ref s1 inb ao (Some (w, wj)) fl) as [[[[j1 u1] o1] c1] m1].
  unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R, HB |- *. destruct R as [RJ' E].
  injection E as E1 E2 E3. subst u2 o2 c2. split; [reflexivity|]. split; [exact RJ' | exact HB].
Qed.

(** RtMFoS's windowBits test (its Z2Inst.iwb_okb text). *)
Definition iwb_okbJ (iwb : Z) : bool :=
  (iwb =? 0) || ((8 <=? iwb) && (iwb <=? 15)) || (iwb =? 16) || ((24 <=? iwb) && (iwb <=? 31))
  || ((-15 <=? iwb) && (iwb <=? -8)) || (iwb =? 32) || ((40 <=? iwb) && (iwb <=? 47)).

Lemma iwb_okbJ_ok : forall iwb, iwb_okbJ iwb = true -> iwb_ok iwb.
Proof.
  intros iwb H. unfold iwb_okbJ in H. unfold iwb_ok, iwb_zg, iwb_raw, iwb_auto.
  rewrite !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le in H. lia.
Qed.

Lemma RI_cntJ : forall s1 s2, RIJ s1 s2 -> i_tin s1 = i_tin s2 /\ i_tout s1 = i_tout s2.
Proof. intros s1 s2 (_ & _ & (Ei & Eo & _) & _). unfold i_tin, i_tout. split; [exact Ei | exact Eo]. Qed.

(** ** WBQ along the agent side, and the relation RtMFoS takes *)

Lemma ifin_x : forall (i : istate ptr) w r, ii_x (zq_st (ifin i w r)) = fst r.
Proof. intros i w [s' zr]. reflexivity. Qed.

Lemma ic_atJ_st : forall (s : istate ptr) inb ao a fl,
  ic_stJ (ic_atJ s inb ao a fl) = zq_st (zstep ivar_ref s inb ao a fl).
Proof.
  intros s inb ao a fl. unfold ic_atJ, ic_stJ, zq_st.
  destruct (zstep ivar_ref s inb ao a fl) as [[[[i1 u] o] c] m]. reflexivity.
Qed.

Lemma zstep_wbq_grant : forall (i : istate ptr) inb ao pw jw fl, Z2WbAsk.WBQ (ii_x i) ->
  Z2WbAsk.WBQ (ii_x (zq_st (zstep ivar_ref i inb ao (Some (pw, jw)) fl))).
Proof.
  intros i inb ao pw jw fl H. unfold zstep.
  destruct (izc_ok inb ao); cbn [negb]; [| exact H].
  cbv zeta. destruct (ii_w i).
  - rewrite ifin_x. exact (Z2WbAsk.inflate_p_wbq None (ii_x i) (izc i inb ao) fl H).
  - destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)); cbv iota.
    + rewrite ifin_x. exact (Z2WbAsk.inflate_p_wbq _ (ii_x i) (izc i inb ao) fl H).
    + rewrite ifin_x. exact (Z2WbAsk.inflate_p_wbq None (ii_x i) (izc i inb ao) fl H).
Qed.

Lemma zstep_wbq_noask : forall (i : istate ptr) inb ao fl, iaskJ i inb ao fl = None -> Z2WbAsk.WBQ (ii_x i) ->
  Z2WbAsk.WBQ (ii_x (zq_st (zstep ivar_ref i inb ao None fl))).
Proof.
  intros i inb ao fl HA H. unfold iaskJ in HA. unfold zstep.
  destruct (izc_ok inb ao) eqn:EK; try rewrite EK in HA; cbn [negb] in HA |- *; [| exact H].
  cbv zeta. destruct (ii_w i) as [w0|] eqn:EW; try rewrite EW in HA.
  - rewrite ifin_x. exact (Z2WbAsk.inflate_p_wbq None (ii_x i) (izc i inb ao) fl H).
  - rewrite HA, ifin_x. exact (Z2WbAsk.inflate_p_wbq None (ii_x i) (izc i inb ao) fl H).
Qed.

Lemma ask_boundJ : forall (i : istate ptr) inb ao fl n, Z2WbAsk.WBQ (ii_x i) -> iaskJ i inb ao fl = Some n ->
  1 <= n <= 32768.
Proof.
  intros i inb ao fl n H HA. unfold iaskJ in HA.
  destruct (izc_ok inb ao) eqn:EK; try rewrite EK in HA; cbn [negb] in HA; [| discriminate HA].
  destruct (ii_w i) as [w0|] eqn:EW; try rewrite EW in HA; [discriminate HA|].
  exact (Z2WbAsk.ask_bound (ii_x i) (izc i inb ao) fl n H HA).
Qed.

Lemma wbq_iW : forall j (p : ptr) iwb, iwb_ok iwb -> Z2WbAsk.WBQ (ii_x (iW j p iwb)).
Proof.
  intros j p iwb Hk. unfold Z2WbAsk.WBQ, Z2WbAsk.WZ. rewrite iW_wbits, iW_wsize.
  split; [left; destruct (iwb_ok_wbits iwb Hk); lia | intros _; reflexivity].
Qed.

Definition RIW (s1 s2 : istate ptr) : Prop := RIJ s1 s2 /\ Z2WbAsk.WBQ (ii_x s1).

Lemma RI_initW : forall j (p : ptr) iwb, iwb_okbJ iwb = true -> RIW (iW j p iwb) (iW [] p0 iwb).
Proof.
  intros j p iwb Hb. pose proof (iwb_okbJ_ok iwb Hb) as Hk.
  split; [exact (RI_initJ j p iwb Hk) | exact (wbq_iW j p iwb Hk)].
Qed.

Lemma RI_noaskW : forall s1 s2 inb ao fl, RIW s1 s2 -> iaskJ s1 inb ao fl = None ->
  ic_obsJ (ic_atJ s1 inb ao None fl) = ic_obsJ (ic_refJ s2 inb ao fl)
  /\ RIW (ic_stJ (ic_atJ s1 inb ao None fl)) (ic_stJ (ic_refJ s2 inb ao fl))
  /\ iblocks (ic_stJ (ic_atJ s1 inb ao None fl)) = iblocks s1.
Proof.
  intros s1 s2 inb ao fl [HR HQ] HA.
  destruct (RI_noaskJ s1 s2 inb ao fl HR HA) as (E1 & E2 & E3).
  split; [exact E1|]. split; [split; [exact E2|] | exact E3].
  rewrite ic_atJ_st. exact (zstep_wbq_noask s1 inb ao fl HA HQ).
Qed.

Lemma RI_askW : forall s1 s2 inb ao fl n w wj, RIW s1 s2 -> iaskJ s1 inb ao fl = Some n ->
  length wj = Z.to_nat n ->
  ic_obsJ (ic_atJ s1 inb ao (Some (w, wj)) fl) = ic_obsJ (ic_refJ s2 inb ao fl)
  /\ RIW (ic_stJ (ic_atJ s1 inb ao (Some (w, wj)) fl)) (ic_stJ (ic_refJ s2 inb ao fl))
  /\ iblocks (ic_stJ (ic_atJ s1 inb ao (Some (w, wj)) fl)) = iblocks s1 ++ [(w, n)] /\ 1 <= n <= 32768.
Proof.
  intros s1 s2 inb ao fl n w wj [HR HQ] HA _.
  destruct (RI_askJ s1 s2 inb ao fl n w wj HR HA) as (E1 & E2 & E3).
  split; [exact E1|]. split; [split; [exact E2|] |].
  - rewrite ic_atJ_st. exact (zstep_wbq_grant s1 inb ao w wj fl HQ).
  - split; [exact E3 | exact (ask_boundJ s1 inb ao fl n HQ HA)].
Qed.

Lemma RI_cntW : forall s1 s2, RIW s1 s2 -> i_tin s1 = i_tin s2 /\ i_tout s1 = i_tout s2.
Proof. intros s1 s2 [HR _]. exact (RI_cntJ s1 s2 HR). Qed.

End RI.
