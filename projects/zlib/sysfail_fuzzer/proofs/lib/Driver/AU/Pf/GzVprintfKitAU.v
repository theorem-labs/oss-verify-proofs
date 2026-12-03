(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzReadLfrS GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls StdioFiles AFrameD F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteSAU GzWriteDSAU GzVprintfSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVprintfPfTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMZ A := (ZIface.SM ZHooksS.zgS A).
Module HRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module HWR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.
Module HTL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVprintfPfTail.

 
 
 
Module GzvThenA.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.Exc.
  Lemma implF_thenV : forall {node A : Type} segs at_node fstep RNG (t : itree node (exc A))
      (Q Q' : exc A -> footprint -> machine_state -> Prop) ms,
    implF segs at_node fstep RNG t Q ms ->
    (forall r RNG' ms', Q r RNG' ms' -> evtF segs RNG' (Q' r RNG') ms') ->
    implF segs at_node fstep RNG t Q' ms.
  Proof.
    intros node A segs at_node fstep RNG t. revert RNG. induction t as [r|n k IH]; intros RNG Q Q' ms H K.
    - cbn in H |- *. eapply evtF_cut; [exact H|]. intros ms' H'. exact (K _ _ _ H').
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' Q Q' _ (Hk rsp RNG' HF) K).
  Qed.
End GzvThenA.

 
Lemma gzv_word_of_unsignedA : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

 
 
 
Lemma gzv_shr3_offA : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma gzv_zeros_nthA : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



Ltac gzv_vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (gzv_shr3_offA x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Ltac gzv_shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (gzv_zeros_nthA n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Section GzVprintfLiftA.
  Context {rc : runConstT}.

   
  Lemma gzv_implMDA_prefixA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAUS RNG (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms') ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF. exact H'.
  Qed.

   
  Lemma gzv_implMDA_thenA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
      (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms ->
    (forall a s' RNG' ms', Q a s' RNG' ms' -> ExecF.evtF psegsAUS RNG' (Q' a s' RNG') ms') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q' ms.
  Proof.
    intros A RNG c s Q Q' ms H K. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF in *. unfold ZliftSKitF.implMF in *.
    eapply GzvThenA.implF_thenV; [exact H|]. intros r RNG' ms'.
    destruct r as [|p]; cbn; intros HQ; [apply ExecF.evtF_done; exact HQ | exact (K _ _ _ _ HQ)].
  Qed.
End GzVprintfLiftA.

 
Lemma gzv_blk_ofA : forall gz_defrep gz_infrep (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst),
  GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g -> GzHandleSAU.gz_blkA m p.
Proof.
  intros gz_defrep gz_infrep m L p g H.
  destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & H).
  repeat match type of H with _ /\ _ => destruct H as [_ H] end.
  exact H.
Qed.

 
Lemma gzv_ticks_splitA : GzVprintfSAU.GZVPRINTF_TICKS_A =
  GzOpenS.GZERROR_TICKS + GzWriteSAU.GZINIT_TICKS_AU + GzWriteSAU.GZZERO_TICKS_AU + GzWriteSAU.GZCOMP_TICKS_AU
  + GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS.
Proof. reflexivity. Qed.

Lemma gzv_ticks_valA : GzVprintfSAU.GZVPRINTF_TICKS_A = 42 /\ GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS = 9.
Proof. split; reflexivity. Qed.

 
 
 
 
Lemma gzv_img_boundsA : 232 <= AddrAUS.img_lo /\ AddrAUS.img_lo <= AddrAUS.img_hi /\ AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
  /\ AddrAUS.img_lo mod 64 = 0 /\ AddrAUS.img_hi mod 64 = 0.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. split; [lia|]. split; [lia|]. split; [lia|]. split; reflexivity. Qed.

 
Lemma gzv_got_ssp_relroA :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma gzv_ssp_guard_rangeA :
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 <= 2 ^ 64.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma gzv_ro_lowA : forall x, AddrAUS.img_lo <= x < AddrAUS.seg2_lo -> Mem.ro_addr psegsAUS (Mem.wa x) = true.
Proof.
  intros x Hx. rewrite DAUSImg.p_ro_addr. unfold Mem.wa. rewrite unsigned_lit by lia.
  apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

 
 
 
Lemma gzv_bytes_agreeA : forall segs (m m' : mem) A bs, bytes_at segs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & H2) E. split; [lia|]. split; [lia|]. intros i Hi. rewrite <- (H2 i Hi).
  unfold mrd. rewrite (E (A + Z.of_nat i)) by lia. reflexivity.
Qed.

 
Lemma gzv_rw_cells_agreeA : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf Hb] Hw] E. split; [split; [exact Hwf|]|].
  - apply (gzv_bytes_agreeA segs m m' A _ Hb). intros a Ha. rewrite cells_bytes_length in Ha by exact Hwf.
    replace a with (A + (a - A)) by lia. apply E. lia.
  - exact (AFrameD.wr_at_agree segs m m' A _ Hw E).
Qed.

 
Lemma gzv_fmt_keepA : forall (m m' : mem) A bs, bytes_at psegsAUS m A bs -> mem_inv psegsAUS m -> mem_inv psegsAUS m' ->
  AddrAUS.img_lo <= A -> A + Z.of_nat (length bs) <= AddrAUS.seg2_lo -> bytes_at psegsAUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H2) MI MI' HA HB. split; [lia|]. split; [lia|]. intros i Hi. rewrite <- (H2 i Hi).
  assert (RO : Mem.ro_addr psegsAUS (Mem.wa (A + Z.of_nat i)) = true) by (apply gzv_ro_lowA; lia).
  rewrite (RoLitSAU.ro_mrd_romSAU m' _ MI' RO), (RoLitSAU.ro_mrd_romSAU m _ MI RO). reflexivity.
Qed.

 
Lemma gzv_get136A : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 136) [GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  rewrite HTL.gzc_split in Hc. apply Startup_kit.rw_cells_app in Hc as [_ H2].
  apply Startup_kit.rw_cells_app in H2 as [H3 _].
  rewrite HTL.gzc_pre_size in H3. exact H3.
Qed.

 
Lemma gzv_stall_litA : RoLitSAU.ro_lit GzVprintfSAU.STALL_SA STALL_MSG.
Proof.
  assert (E : STALL_MSG = RoLitSAU.GzMsg.printf_stall) by reflexivity. rewrite E. unfold GzVprintfSAU.STALL_SA.
  apply RoLitSAU.gz_ro_lits_ok. unfold RoLitSAU.gz_ro_lits. cbn [In]. repeat (first [left; reflexivity | right]).
Qed.

 
 
 
Definition gzv_tl_advA (g : gzst) (r : Z) : gzst :=
  gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g).
Definition gzv_tl_undoA (g : gzst) (r : Z) : gzst :=
  gz_set_pos (SysState.s64 (gz_pos g - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g - r)) g).
Definition gzv_tl_kA (r : Z) (p : Z * gzst) (hk : GH) : SMZ (Z * gzst) :=
  let '(v, g) := p in
  if v =? 1 then
    if negb (gz_again (gzv_tl_undoA g r) =? 0) then gzv_stall hk (gzv_tl_undoA g r)
    else ZIface.sret (gz_err (gzv_tl_undoA g r), gzv_tl_undoA g r)
  else if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
  else ZIface.sret (r, g).

Lemma gzv_tl_splitA : forall (hk : GH) g r,
  gzv_tail hk g r = ZIface.sbind (vacate_x hk (gzv_tl_advA g r)) (fun p => gzv_tl_kA r p hk).
Proof. intros hk g r. reflexivity. Qed.

Lemma gzv_vac_lfrA : forall g, HRF.gz_lfr ZHooksD.G0 (fun hk => vacate_x hk g).
Proof.
  intros g. unfold vacate_x. destruct (gz_next_in g) as [q | a].
  - destruct (q + gz_avail_in g <=? gz_size g); [apply HRF.gz_lfr_ret |].
    apply HRF.gz_lfr_bind; [apply HWR.lfr_comp_x |].
    intros [[x g1] e]. cbv beta iota zeta. destruct (gz_avail_in g1 =? 0); apply HRF.gz_lfr_ret.
  - apply HRF.gz_lfr_ret.
Qed.

Lemma gzv_tl_k_lfrA : forall r p, HRF.gz_lfr ZHooksD.G0 (gzv_tl_kA r p).
Proof.
  intros r [v g]. unfold gzv_tl_kA.
  apply HRF.gz_lfr_if.
  - apply HRF.gz_lfr_if.
    + unfold gzv_stall. apply HRF.gz_lfr_bind;
        [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadLfrS.gz_error_h_lfr | intros; apply HRF.gz_lfr_ret].
    + apply HRF.gz_lfr_ret.
  - apply HRF.gz_lfr_if; apply HRF.gz_lfr_ret.
Qed.

Lemma gzv_tail_lfrA : forall g r, HRF.gz_lfr ZHooksD.G0 (fun hk => gzv_tail hk g r).
Proof.
  intros g r. exact (HRF.gz_lfr_bind ZHooksD.G0 _ _ (gzv_vac_lfrA (gzv_tl_advA g r)) (gzv_tl_k_lfrA r)).
Qed.

 
Lemma gzv_max_nonnegA : forall a b, 0 <= a -> 0 <= b -> 0 <= Z.max a b.
Proof. intros a b Ha Hb. destruct (Z.max_spec a b) as [[_ E]|[_ E]]; rewrite E; assumption. Qed.

Lemma gzv_mod16_divideA : forall x, x mod 16 = 0 <-> Z.divide 16 x.
Proof. intros x. apply Z.mod_divide. discriminate. Qed.

Lemma gzv_div16_maxA : forall a b, Z.divide 16 a -> Z.divide 16 b -> Z.divide 16 (Z.max a b).
Proof. intros a b Ha Hb. destruct (Z.max_spec a b) as [[_ E]|[_ E]]; rewrite E; assumption. Qed.

Section GzVprintfKitA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                                  GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                                  AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis HIDEP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_snA.ICVSN_DEPTH + 64 <= ICVSN_DEPTH_A.
   
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  

  Hypothesis H_SSPC :
    (forall (LBs : list ablock) (sp a : Z),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard <= a
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 ->
       aclientS LBs sp a /\ ~ xsysA (Z_to_bv 64 RATPA) a)
    /\ (forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (i : Z),
       AHEAPS L RNG s LBs m ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp <= i
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + 8 ->
       m (Mem.wa i) = None).

   
  Lemma gzv_depthsA :
    128 + GZERROR_DEPTH_A <= STK
    /\ 128 + GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A <= STK
    /\ 128 + GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
               MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A <= STK
    /\ 128 + GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
               MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A <= STK
    /\ 128 + AMEMMOVE_DEPTH_A <= STK /\ 128 + ICVSN_DEPTH_A <= STK /\ 128 + GZVACATE_DEPTH_A <= STK.
  Proof. unfold GzVprintfSAU.GZVPRINTF_DEPTH_A, GzWriteDSAU.GZVPRINTF_FRAME_AU. lia. Qed.

   
  Lemma gzv_tail_seqA : forall (RNG : footprint) (d : DSA) (n1 j1 n2 j2 : Z) (own1 : list N)
      (R1 : Z * gzst -> list N -> Prop) (own2 : Z * gzst -> list N) (R2 : Z * gzst -> Z * gzst -> list N -> Prop)
      (s : PStateA) (Q1 Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state)
      (g : gzst) (r : Z),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    HRF.gz_runL n1 j1 ZHooksD.G0 (fun hk => vacate_x hk (gzv_tl_advA g r)) own1 R1 ->
    (forall a1 kept, R1 a1 kept -> HRF.gz_runL n2 j2 ZHooksD.G0 (gzv_tl_kA r a1) (own2 a1) (R2 a1)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                         (fun hk => vacate_x hk (gzv_tl_advA g r)) d) s Q1 ms ->
    (forall a1 d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (gzv_tl_kA r a1) d1) s1 Q ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => gzv_tail hk g r) d) s Q ms.
  Proof.
    intros RNG d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms g r SW RL1 RL2 CALL CONT.
    change (fun hk => gzv_tail hk g r)
      with (fun hk : GH => ZIface.sbind (vacate_x hk (gzv_tl_advA g r)) (fun p => gzv_tl_kA r p hk)).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
             (fun hk => vacate_x hk (gzv_tl_advA g r)) (gzv_tl_kA r) d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms
             SW RL1 RL2 (gzv_tl_k_lfrA r) CALL CONT).
  Qed.

   
  Lemma gzv_stk_minA : 128 + 8128 <= STK.
  Proof.
    pose proof HIDEP as H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_snA.ICVSN_DEPTH in H.
    pose proof gzv_depthsA as D. lia.
  Qed.

   
   
   
  Lemma gzv_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B T p kS,
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 128 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - STK
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 128 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
          /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B T p kS Hpre IkS AkS SkS.
    pose proof gzv_stk_minA as HS0.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallAU.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
              /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    assert (Hin : In kS (LB ++ LBL)) by (apply in_or_app; right; exact IkS).
    assert (INB : In (GzCallAU.to_ablockS kS) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB kS Hin) as (B0 & BS0 & B1).
    destruct (L4 _ _ _ _ _ kS P1 INB) as (R1 & R2).
    rewrite AkS in R1, R2, B0, B1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size kS) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|]. split; [lia|]. split; [lia|]. split; [exact LD|].
    split; [apply (ExecF.rng_sub RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact F1 | lia | lia]|].
    split; [exact F3|]. split; [exact (L6 m P11)|]. split; [exact (conj R1 R2)|].
    split; [left; lia|]. split; [lia | exact HB].
  Qed.

   
   
   
   
  Lemma gzv_va_keepA : forall (LBs : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem) (VA : Z) (slots : list word),
    apresS LBs sp X m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area m VA slots ->
    (forall x, VA <= x < VA + 8 * Z.of_nat (length slots) -> aclientS LBs sp x /\ ~ X x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area m' VA slots.
  Proof.
    intros LBs sp X m m' VA slots AP VAA HC. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area_bound _ _ _ VAA) as VB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area in *. apply (gzv_bytes_agreeA _ m m' VA _ VAA). intros a Ha.
    rewrite Arr.u64s_length in Ha. destruct (HC a ltac:(lia)) as [CL NX].
    exact (proj1 (C_APRES LBs sp X m m' a AP ltac:(lia) CL NX)).
  Qed.

   
  Lemma gzv_str_keepA : forall (LBs : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem) (a : Z) (bs : list byte),
    apresS LBs sp X m m' -> mem_inv psegsAUS m -> mem_inv psegsAUS m' -> bytes_at psegsAUS m a bs ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (aclientS LBs sp x /\ ~ X x) \/ Mem.ro_addr psegsAUS (Z_to_bv 64 x) = true) ->
    bytes_at psegsAUS m' a bs.
  Proof.
    intros LBs sp X m m' a bs AP MI MI' B HC. pose proof B as (B0 & B1 & B2).
    split; [lia|]. split; [lia|]. intros i Hi. rewrite <- (B2 i Hi).
    destruct (HC (a + Z.of_nat i) ltac:(lia)) as [[CL NX] | RO].
    - unfold mrd. rewrite (proj1 (C_APRES LBs sp X m m' (a + Z.of_nat i) AP ltac:(lia) CL NX)). reflexivity.
    - assert (R : Mem.ro_addr psegsAUS (Mem.wa (a + Z.of_nat i)) = true) by (unfold Mem.wa; exact RO).
      rewrite (RoLitSAU.ro_mrd_romSAU m' _ MI' R), (RoLitSAU.ro_mrd_romSAU m _ MI R). reflexivity.
  Qed.

   
  Lemma gzv_ssp_keepA : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (sp : Z) (X : Z -> Prop) (m m' : mem) (tp canary : word),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    apresS LBs sp (fun a => X a \/ xsysA tp a) m m' ->
    tp = Z_to_bv 64 RATPA ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard <= a
                 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 -> ~ X a) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m canary ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m' canary.
  Proof.
    intros L L' RNG RNG' s s' LBs LBs' sp X m m' tp canary HA HA' AP Etp NX [G1 G2].
    destruct H_SSPC as [HG HR]. pose proof gzv_ssp_guard_rangeA as GR.
    split.
    - apply (gzv_rw_cells_agreeA _ m m' _ _ G1). intros i Hi. cbn [cells_size csize] in Hi.
      rewrite (HR L' RNG' s' LBs' m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + i) HA' ltac:(lia)).
      rewrite (HR L RNG s LBs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + i) HA ltac:(lia)).
      reflexivity.
    - apply (gzv_rw_cells_agreeA _ m m' _ _ G2). intros i Hi. cbn [cells_size csize] in Hi.
      destruct (HG LBs sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + i) ltac:(lia))
        as [CL NXS].
      refine (proj1 (C_APRES LBs sp _ m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + i)
                       AP ltac:(lia) CL _)).
      intros [H | H];
        [exact (NX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + i) ltac:(lia) H)
        | subst tp; exact (NXS H)].
  Qed.

   
  Lemma gzv_stall_shA : forall (m : mem), GzVprintfSAU.GZV_SHZ_A AHEAPS glob_shzS -> glob_shzS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m GzVprintfSAU.STALL_SA (Prelim.zlength STALL_MSG + 1).
  Proof.
    intros m [_ GS] G. apply GS; [| exact G |].
    { assert (EL0 : Prelim.zlength STALL_MSG + 1 = Z.of_nat (length RoLitSAU.GzMsg.printf_stall) + 1) by reflexivity.
      rewrite EL0. lia. }
    unfold GzVprintfSAU.gzv_globA.
    assert (EL : Prelim.zlength STALL_MSG + 1 = Z.of_nat (length RoLitSAU.GzMsg.printf_stall) + 1) by reflexivity.
    rewrite EL. exists GzVprintfSAU.STALL_SA, (Z.of_nat (length RoLitSAU.GzMsg.printf_stall) + 1).
    split; [unfold GzVprintfSAU.STALL_SA; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.row_in |].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA, GzVprintfSAU.STALL_SA; lia | lia].
  Qed.

   
  

   
   
  Hypothesis HDEPTHS : 0 <= DEFL_DEPTH_A /\ DEFL_DEPTH_A mod 16 = 0
    /\ 0 <= TMALLOC_DEPTH_A /\ TMALLOC_DEPTH_A mod 16 = 0 /\ 0 <= FREE_DEPTH_A /\ FREE_DEPTH_A mod 16 = 0
    /\ 0 <= TSWRITE_DEPTH_A /\ TSWRITE_DEPTH_A mod 16 = 0 /\ 0 < GZERROR_DEPTH_A /\ GZERROR_DEPTH_A mod 16 = 0
    /\ 0 <= MEMSET_DEPTH_A /\ MEMSET_DEPTH_A mod 16 = 0 /\ 0 <= MEMCPY_DEPTH_A /\ MEMCPY_DEPTH_A mod 16 = 0
    /\ 0 <= STRERR_DEPTH_A /\ STRERR_DEPTH_A mod 16 = 0 /\ 0 <= ERRNO_DEPTH_A /\ ERRNO_DEPTH_A mod 16 = 0
    /\ 0 <= GZVACATE_DEPTH_A /\ GZVACATE_DEPTH_A mod 16 = 0 /\ 0 <= AMEMMOVE_DEPTH_A /\ AMEMMOVE_DEPTH_A mod 16 = 0
    /\ 0 <= ICVSN_DEPTH_A /\ ICVSN_DEPTH_A mod 16 = 0.

  

  Lemma gzv_depths_posA :
    0 < GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
    /\ 0 < GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
             MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
    /\ 0 < GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
             MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
    /\ 0 < GZERROR_DEPTH_A
    /\ GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A mod 16 = 0
    /\ GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
             MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A mod 16 = 0
    /\ GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
             MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A mod 16 = 0.
  Proof.
    pose proof HDEPTHS as HD.
    destruct HD as (P1 & M1 & P2 & M2 & P3 & M3 & P4 & M4 & P5 & M5 & P6 & M6
                    & P7 & M7 & P8 & M8 & P9 & M9 & P10 & M10 & P11 & M11 & P12 & M12).
    unfold GzWriteSAU.GZZERO_DEPTH_AU, GzWriteSAU.GZCOMP_DEPTH_AU, GzWriteSAU.GZCOMP_NOREC_DEPTH_AU, GzWriteSAU.GZCOMP_CALLEES_AU,
      GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZINIT_FRAME_AU, GzWriteDSAU.GZZERO_FRAME_AU, GzWriteDSAU.GZCOMP_FRAME_AU.
    repeat match goal with |- _ /\ _ => split end.
    all: repeat match goal with
         | |- Z.lt _ (Z.add _ _) => apply Z.add_pos_nonneg
         | |- Z.le _ (Z.add _ _) => apply Z.add_nonneg_nonneg
         | |- Z.le _ (Z.max _ _) => apply gzv_max_nonnegA
         | |- Z.modulo _ _ = _ => apply (proj2 (gzv_mod16_divideA _))
         | |- Z.divide _ (Z.add _ _) => apply Z.divide_add_r
         | |- Z.divide _ (Z.max _ _) => apply gzv_div16_maxA
         | |- Z.divide _ _ => apply (proj1 (gzv_mod16_divideA _)); first [assumption | reflexivity]
         end.
    all: first [assumption | apply Z.lt_le_incl; assumption | apply Z.ltb_lt; reflexivity
               | apply Z.leb_le; reflexivity].
  Qed.
End GzVprintfKitA.
