(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio ZApi ZInst ZApiF ZInstF Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface ZApiInst ZApiInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState Inflate InflateSync ZSyncInst ZSyncRel ZSyncStep ZSyncStep2 ZSyncStep3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD RefInflateSafeS2 RefInflateEqD RefInflateEqS RefInflateEqU RefInflateSafeTY ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Zlib_iface Zh_kit Z_ikit Z_irep Startup_glue Zc_iface Z_irepF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_isync_defs Zf_iresetG Zf_isync_srch Zf_isync_pro Zf_isync_drn Zf_isync_cmt Zf_isync_walk Zf_isync_fit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
#[local] Transparent the_zapi.

(* ---- small list and byte facts ---- *)

Lemma g_Forall_firstn : forall (P : Z -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn [firstn]; try constructor; inversion H; subst; auto. Qed.
Lemma g_Forall_skipn : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn [skipn]; try assumption; inversion H; subst; auto. Qed.

Lemma g_bytes_at_sub : forall m A (l : list byte) k n,
  bytes_at psegs m A l -> (k <= length l)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof.
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma g_wrap64_id : forall x, 0 <= x < 2^64 -> ZIface.wrap64 x = x.
Proof. intros x H. unfold ZIface.wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(* [what inflateSync writes lies inside the statement's footprint] *)
Lemma isy_sub_stmt : forall (L : ilay) lo (sp : word) (w : option bptr) (sp_ : bptr),
  sub_fp (isy_W L lo sp)
         ([(lo, bv_unsigned sp); (il_S L, il_S L + ZS_SIZEOF)]
          ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) (iblk_list w (il_Aw L) sp_ (il_As L))).
Proof.
  intros L lo sp w sp_ x H. unfold isy_W. unfold ZS_SIZEOF, iblk_list in H.
  destruct w as [wp|]; cbn [app map outside blk_addr blk_size fst snd] in *; intuition lia.
Qed.

(* [the state's arrays and the window lie outside what inflateSync writes] *)
Lemma isy_disj : forall (L : ilay) lo (sp : word) a n,
  il_As L + 168 <= a -> a + n <= il_As L + 7160 -> il_As L + 7176 <= lo -> bv_unsigned sp <= il_S L -> lo <= bv_unsigned sp ->
  disjoint_from (isy_W L lo sp) a n.
Proof. intros L lo sp a n H1 H2 H3 H4 H5. unfold isy_W. cbn [disjoint_from]. repeat split; lia. Qed.

Lemma isy_disj_win : forall (L : ilay) lo (sp : word),
  (il_As L + 7176 <= il_Aw L \/ il_Aw L + 32768 <= il_As L) -> il_Aw L + 32768 <= lo -> bv_unsigned sp <= il_S L -> lo <= bv_unsigned sp ->
  disjoint_from (isy_W L lo sp) (il_Aw L) 32768.
Proof. intros L lo sp H1 H2 H3 H4. unfold isy_W. cbn [disjoint_from]. repeat split; lia. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation zf := the_zapiF.

Theorem inflateSync_proofF : forall R : zreps, zr_i R = zr_i_defF -> inflateSync_stmtF R.
Proof.
  intros R ER. unfold inflateSync_stmtF. intros until B.
  intros ZP ZR CARR LCL CR C0 TI0 A0 TIA A31 FL0 ND NM B40 NF RW5 PIN BLO APART ZLS SIF STK CEIL GTOP LO SP16 SPB B63 MI EA0.
  rewrite ER in ZR. destruct ZR as (sa & L & w & sp_ & ES & EL & HW & [HZq HST] & HREL & HTY & HP).
  subst S LBz.
  change (if_total_in zf is) with (ZIface.zs_total_in (ZApiInst.iz_z is)) in *.
  change (if_total_out zf is) with (ZIface.zs_total_out (ZApiInst.iz_z is)) in *.
  set (z := ZApiInst.iz_z is) in *. set (ti := ZIface.zs_total_in z) in *. set (to := ZIface.zs_total_out z) in *.
  (* the two states' facts *)
  pose proof HREL as (HQ & HU & I1 & I2 & ERW & ERB).
  pose proof HQ as HQ1. unfold IEQ in HQ1. cbv zeta in HQ1.
  destruct HQ1 as ((Qmode & Qlast & Qwrap & Qhavedict & Qflags & Qdmax & Qtotal & Qhead & Qwbits & Qwsize & Qwhave & Qwnext
                    & Qwblk & Qhold & Qbits & Qrest) & _).
  pose proof HP as (PW & PB & PH & PF & PG & PL & PD & PWin & PRW & PRB).
  assert (Fa : is_flags sa = 0) by (rewrite <- Qflags; exact FL0).
  assert (Ba : is_bits sa < 40) by (rewrite <- Qbits; exact B40).
  pose proof I1 as (CO1 & (HB1a & HB1b) & MF1).
  assert (MR : HEAD <= is_mode sa <= MEM) by (exact (MF_mode_range _ _ _ _ MF1)).
  assert (RM : HEAD <= is_mode sa <= SYNC) by (unfold HEAD, MEM, SYNC in *; lia).
  assert (NS : is_mode sa <> SYNC) by (unfold HEAD, MEM, SYNC in *; lia).
  assert (RH : 0 <= is_hold sa < 2^64).
  { assert (2 ^ is_bits sa <= 2 ^ 63) by (apply Z.pow_le_mono_r; lia). lia. }
  set (k := Z.to_nat (is_bits sa / 8)). set (r := is_bits sa mod 8).
  assert (D8 : 0 <= is_bits sa / 8 < 5) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (RB : is_bits sa = 8 * Z.of_nat k + r) by (unfold k, r; rewrite Z2Nat.id by lia; apply Z.div_mod; lia).
  assert (Rr : 0 <= r < 8) by (unfold r; apply Z.mod_pos_bound; lia).
  assert (Rk : (k <= 4)%nat) by (unfold k; lia).
  (* the cells *)
  destruct HZq as (dt & p3 & resv & HZq).
  pose proof HST as [GA GT Gl Gw Gc Gwin ARRS LAY].
  pose proof LAY as [(As0 & _ & _ & _) LAYW].
  assert (ZS : rw_cells psegs m (il_S L)
                 (irg_strm (il_As L) (C + ti) ain ti no ao to p1 p2 (Z_to_bv 64 (imsg_ptr (ZIface.zs_msg z))) (Z_to_bv 64 0) dt p3
                    (Z_to_bv 64 (ZIface.zs_adler z)) resv)).
  { unfold irg_strm. apply rw_cells_app. split; [exact ZP|].
    change (Z.of_nat (cells_size (zs_pub (C + ti) ain ti no ao to p1 p2))) with 48. unfold izs_priv_cells in HZq. exact HZq. }
  (* the input *)
  set (inl := ZIface.zfirstn ain (ZIface.zskipn ti comprc)).
  set (inb := to_bytes inl).
  unfold zlength in LCL.
  assert (HL : Z.of_nat (length inb) = ain).
  { unfold inb, inl, to_bytes, ZIface.zfirstn, ZIface.zskipn. rewrite length_map, length_firstn, length_skipn. lia. }
  assert (BYI : bytes_at psegs m (C + ti) inb).
  { destruct CARR as [CB _].
    pose proof (g_bytes_at_sub m C (to_bytes comprc) (Z.to_nat ti) (Z.to_nat ain) CB ltac:(unfold to_bytes; rewrite length_map; lia)) as H.
    rewrite Z2Nat.id in H by lia. unfold to_bytes in H. rewrite skipn_map, firstn_map in H.
    unfold inb, inl, to_bytes, ZIface.zfirstn, ZIface.zskipn. exact H. }
  assert (EIN : bz8 inb = inl).
  { unfold inb, to_bytes. apply bz8_to_bytes. unfold inl, ZIface.zfirstn, ZIface.zskipn. apply g_Forall_firstn, g_Forall_skipn. exact CR. }
  (* placement *)
  destruct SIF as (SIF1 & SIF2 & SIF3). unfold ZS_SIZEOF in SIF2.
  assert (INB : In (sp_, il_As L, 7176) (iblk_list w (il_Aw L) sp_ (il_As L))) by (unfold iblk_list; apply in_or_app; right; left; reflexivity).
  pose proof (APART _ INB) as AP1. unfold blk_addr, blk_size in AP1. cbn [fst snd] in AP1.
  pose proof (BLO _ INB) as HC1. unfold blk_addr, blk_size in HC1. cbn [fst snd] in HC1.
  assert (HC2 : is_window_blk sa <> None -> il_Aw L + 32768 <= lo).
  { intros NE. destruct w as [wp|]; [|exfalso; apply NE; apply HW; reflexivity].
    pose proof (BLO (wp, il_Aw L, 32768) ltac:(unfold iblk_list; apply in_or_app; left; left; reflexivity)) as H0.
    unfold blk_addr, blk_size in H0. cbn [fst snd] in H0. exact H0. }
  unfold Z_INFLATE_STACK, RMALLOC_STACK in LO. unfold GLOBALS_TOP in GTOP.
  (* the walk *)
  subst a0.
  eapply evt_mono.
  { eapply (isy_walk L sa lo (C + ti) ain ti no ao to p1 p2 _ _ dt p3 _ resv k r inb);
      [ exact STK | lia | lia | exact ZS | exact GA | exact GT | exact RM | exact NS | exact RB | exact Rr | exact Rk | exact RH
      | exact PB | exact Fa | exact BYI | exact HL | lia | lia | lia | lia | lia | lia | lia | lia | lia | exact As0 | lia | exact MI ]. }
  intros ms' (m' & CASES).
  (* the model *)
  unfold inflateSync_postF.
  change (if_sync zf comprc is ain) with (zi_sync comprc is ain). unfold zi_sync.
  destruct (sync_rel_step sa is comprc ain HREL HP HTY FL0 ND NM) as [RZ ROK].
  set (zc := ZApiInst.zi_zcall comprc is ain 0) in *.
  assert (EZC : zc = ZIface.mkZCall (bz8 inb) 0 z) by (rewrite EIN; reflexivity).
  clearbody zc. subst zc.
  assert (LIN : ZIface.zlength (bz8 inb) = ain) by (unfold ZIface.zlength; rewrite bz8_length; exact HL).
  cbn [ZIface.zc_input] in *. rewrite LIN.
  assert (C1 : inflateStateCheck sa = false) by (apply INV_check; exact I1).
  assert (PS : inflateSync_p sa (ZIface.mkZCall (bz8 inb) 0 z) = sync_pure sa (ZIface.mkZCall (bz8 inb) 0 z))
    by (apply inflateSync_p_pure; [exact C1 | lia | lia]).
  rewrite PS in RZ, ROK.
  destruct (isy_fit sa (ZIface.mkZCall (bz8 inb) 0 z) k r NS Fa PRW RB Rr) as [FB FN]. cbv zeta in FB, FN.
  cbn [ZIface.zc_input ZIface.zc_strm] in FB, FN. rewrite LIN in FB, FN. fold (isy_gl sa k r inb) in FN.
  destruct (isy_gl_range sa k r inb) as [RG RLEN].
  destruct (inflateSync_p (ZApiInst.iz_s is) (ZIface.mkZCall (bz8 inb) 0 z)) as [sm' zr] eqn:EM. cbn [fst snd] in RZ, ROK.
  destruct CASES as [(E0 & EB & RET & ZS') | [(NB & NG & RET & ZS') | (NB & G4 & RET & ZS' & GA' & GT')]].
  - (* Z_BUF_ERROR *)
    assert (EC : (ain =? 0) && (is_bits sa <? 8) = true).
    { apply andb_true_intro. split; [apply Z.eqb_eq; exact E0| apply Z.ltb_lt; exact EB]. }
    rewrite (FB EC) in RZ. cbn [snd] in RZ. subst zr.
    cbn [ZIface.zr_strm ZIface.zr_consumed ZIface.zr_rc].
    unfold isy_retm in RET.
    destruct RET as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & A0' & MU & WM & MI' & STK').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', p1, p2.
    split; [reflexivity|].
    split; [exact (munch_weaken _ _ _ _ (isy_sub_stmt L lo sp w sp_) MU)|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact A0'|].
    split.
    + unfold irg_strm in ZS'. apply rw_cells_app in ZS'. destruct ZS' as [ZP' _]. rewrite ?LIN.
      change (if_total_in zf (ZApiInst.mkIZ sm' z)) with ti. change (if_total_out zf (ZApiInst.mkIZ sm' z)) with to.
      replace (ain - 0) with ain by lia. exact ZP'.
    + intros H. exfalso. revert H. unfold ZIface.Z_BUF_ERROR, Z_OK. lia.
  - (* Z_DATA_ERROR *)
    assert (EC : (ain =? 0) && (is_bits sa <? 8) = false).
    { apply andb_false_iff. destruct (Z.eq_dec ain 0) as [E|E]; [right; apply Z.ltb_ge; lia| left; apply Z.eqb_neq; exact E]. }
    rewrite (proj1 (FN EC) NG) in RZ. cbn [snd] in RZ. subst zr.
    cbn [ZIface.zr_strm ZIface.zr_consumed ZIface.zr_rc].
    unfold isy_retm in RET.
    destruct RET as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & A0' & MU & WM & MI' & STK').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', p1, p2.
    split; [reflexivity|].
    split; [exact (munch_weaken _ _ _ _ (isy_sub_stmt L lo sp w sp_) MU)|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact A0'|].
    split.
    + unfold irg_strm in ZS'. apply rw_cells_app in ZS'. destruct ZS' as [ZP' _]. rewrite ?LIN.
      change (if_total_in zf (ZApiInst.mkIZ sm' (ZIface.zs_set_total_in (ZIface.wrap64 (ti + snd (isy_gl sa k r inb))) z)))
        with (ZIface.wrap64 (ti + snd (isy_gl sa k r inb))).
      change (if_total_out zf (ZApiInst.mkIZ sm' (ZIface.zs_set_total_in (ZIface.wrap64 (ti + snd (isy_gl sa k r inb))) z))) with to.
      rewrite g_wrap64_id by lia.
      replace (C + (ti + snd (isy_gl sa k r inb))) with (C + ti + snd (isy_gl sa k r inb)) by lia.
      exact ZP'.
    + intros H. exfalso. revert H. unfold ZIface.Z_DATA_ERROR, Z_OK. lia.
  - (* Z_OK *)
    assert (EC : (ain =? 0) && (is_bits sa <? 8) = false).
    { apply andb_false_iff. destruct (Z.eq_dec ain 0) as [E|E]; [right; apply Z.ltb_ge; lia| left; apply Z.eqb_neq; exact E]. }
    pose proof (proj2 (FN EC) G4) as EOK. rewrite EOK in RZ, ROK. cbn [fst snd] in RZ, ROK. subst zr.
    cbn [ZIface.zr_strm ZIface.zr_consumed ZIface.zr_rc] in *.
    destruct (ROK eq_refl) as (RC' & RP' & RT').
    unfold isy_retm in RET.
    destruct RET as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & A0' & MU & WM & MI' & STK').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', p1, p2.
    split; [reflexivity|].
    split; [exact (munch_weaken _ _ _ _ (isy_sub_stmt L lo sp w sp_) MU)|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact A0'|].
    unfold irg_strm in ZS'. apply rw_cells_app in ZS'. destruct ZS' as [ZP' ZQ'].
    change (Z.of_nat (cells_size (zs_pub (C + ti + snd (isy_gl sa k r inb)) (ain - snd (isy_gl sa k r inb)) (ti + snd (isy_gl sa k r inb)) no ao to p1 p2))) with 48 in ZQ'.
    set (zF := ZIface.mkZS (ZIface.wrap64 (ti + snd (isy_gl sa k r inb))) to 1 0 ZIface.MSG_NULL) in *.
    split.
    + rewrite ?LIN.
      change (if_total_in zf (ZApiInst.mkIZ sm' zF)) with (ZIface.wrap64 (ti + snd (isy_gl sa k r inb))).
      change (if_total_out zf (ZApiInst.mkIZ sm' zF)) with to.
      rewrite g_wrap64_id by lia.
      replace (C + (ti + snd (isy_gl sa k r inb))) with (C + ti + snd (isy_gl sa k r inb)) by lia.
      exact ZP'.
    + intros _. rewrite ER. unfold zr_i_defF.
      exists (isy_sF (isy_sE sa k r)), L, w, sp_.
      split; [reflexivity|]. split; [reflexivity|].
      split; [unfold isy_sF, irg_st, isy_sE; ired; exact HW|].
      split.
      { split.
        - exists (Z_to_bv 64 0), p3, resv. cbn [ZApiInst.iz_z]. unfold izs_priv_cells. exact ZQ'.
        - constructor.
          + exact GA'.
          + exact GT'.
          + assert (H : ilens m' L sa).
            { eapply (ilens_munch m m' L sa); [exact Gl | exact MU | exact WM |]. apply isy_disj; lia. }
            unfold ilens in *. unfold isy_sF, irg_st, isy_sE. ired. exact H.
          + assert (H : iwork m' L sa).
            { eapply (iwork_munch m m' L sa); [exact Gw | exact MU | exact WM |]. apply isy_disj; lia. }
            unfold iwork in *. unfold isy_sF, irg_st, isy_sE. ired. exact H.
          + assert (H : icodes m' L sa).
            { eapply (icodes_munch m m' L sa); [exact Gc | exact MU | exact WM |]. apply isy_disj; lia. }
            unfold icodes in *. unfold isy_sF, irg_st, isy_sE. ired. exact H.
          + assert (H : iwin m' L sa).
            { eapply (iwin_munch m m' L sa); [exact Gwin | exact MU | exact WM |].
              intros NE. destruct (LAYW NE) as [_ APW]. pose proof (HC2 NE) as CW. unfold apart in APW.
              apply isy_disj_win; lia. }
            unfold iwin in *. unfold isy_sF, irg_st, isy_sE. ired. exact H.
          + unfold iarrs in *. unfold isy_sF, irg_st, isy_sE. ired. exact ARRS.
          + unfold ilay_ok in *. unfold isy_sF, irg_st, isy_sE. ired. exact LAY. }
      split; [exact RC'|]. split; [exact RT'| exact RP'].
Qed.

End WithCeiling0.
