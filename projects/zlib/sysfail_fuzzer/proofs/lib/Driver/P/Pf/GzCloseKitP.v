(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzOpenS TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS.
Import ListNotations.
Open Scope Z_scope.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Lemma gzrep_fieldsP : forall gz_defrep gz_infrep m L p g, gzrep psegsS gz_defrep gz_infrep m L p g ->
  exists pa ma ia oa : Z,
    rw_cells psegsS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsS m (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]
    /\ rw_cells psegsS m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells psegsS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsS m (p + 56) [C8 (Z_to_bv 64 oa)]
    /\ rw_cells psegsS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsS m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ blk_is L (gz_self g) p 248 /\ gz_ranges g /\ gz_apart L g p
    /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None).
Proof.
  intros gz_defrep gz_infrep m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
  exists pa, ma, ia, oa.
  unfold gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                   c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 24) [c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g)] _)) in CL.
  destruct CL as [C24 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 44) [c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 48) [c8 ia; c8 oa] _)) in CL.
  destruct CL as [C48 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 64)
           [c4 (gz_direct g); c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
            c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
            c4 (gz_level g); c4 (gz_strategy g);
            c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn); c8 (gz_skip g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 64 + Z.of_nat (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + (8 + 0))))))))))))) with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 120) [c4 (gz_err g)] _)) in CL.
  destruct CL as [C120 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 124) [CB 4 pad2] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 128) [c8 ma] _)) in CL.
  destruct CL as [C128 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 24) [c4 (gz_mode g)] [c4 (gz_fd g); c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CMD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 24 + Z.of_nat (4 + 0)) with (p + 28) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 28) [c4 (gz_fd g)] [c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CFD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 28 + Z.of_nat (4 + 0)) with (p + 32) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 32) [c8 pa] [c4 (gz_size g)])) in C24.
  destruct C24 as [CPA C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 32 + Z.of_nat (8 + 0)) with (p + 40) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m (p + 48) [c8 ia] [c8 oa])) in C48.
  destruct C48 as [CIA C48]. cbn [cells_size csize c4 c8] in C48.
  replace (p + 48 + Z.of_nat (8 + 0)) with (p + 56) in C48 by lia.
  exact (conj CMD (conj CFD (conj CPA (conj C24 (conj CIA (conj C48 (conj C120 (conj C128
           (conj RS (conj BS (conj RG (conj AP BF)))))))))))).
Qed.

Lemma sx32_big : forall e, 2^31 <= e < 2^32 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 (e - 2^32).
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *.
  Z.div_mod_to_equations. nia.
Qed.

Lemma nodup_app_r : forall {A} (l l' : list A), NoDup (l ++ l') -> NoDup l'.
Proof. intros A l l' H. induction l as [|x l IH]; [exact H|]. inversion H; subst. apply IH. assumption. Qed.

Lemma in_elem : forall {A} (x : A) (l : list A), In x l -> x ∈ l.
Proof. intros A x l. induction l as [|y l IH]; intros H; [destruct H|]. destruct H as [<-|H]; [left| right; exact (IH H)]. Qed.

Lemma sys_close_r : forall s e fd r e' s', SysState.sys_close s e fd = (r, e', s') -> r = 0 \/ r = -1.
Proof.
  intros s e fd r e' s' H. unfold SysState.sys_close in H. destruct (SysState.tick s SysState.K_CLOSE) as [en s1].
  destruct (SysState.desc_of s1 fd); [destruct (SysState.entry_class SysState.K_CLOSE en =? 1)|];
    injection H as <- _ _; auto.
Qed.
Lemma sys_close_e : forall s e1 e2 fd r1 x1 s1 r2 x2 s2, SysState.sys_close s e1 fd = (r1, x1, s1) ->
  SysState.sys_close s e2 fd = (r2, x2, s2) -> r1 = r2 /\ s1 = s2 /\ (x1 = x2 \/ (x1 = e1 /\ x2 = e2)).
Proof.
  intros s e1 e2 fd r1 x1 s1 r2 x2 s2 H1 H2. unfold SysState.sys_close in H1, H2.
  destruct (SysState.tick s SysState.K_CLOSE) as [en s0].
  destruct (SysState.desc_of s0 fd); [destruct (SysState.entry_class SysState.K_CLOSE en =? 1)|];
    injection H1 as <- <- <-; injection H2 as <- <- <-; auto.
Qed.

Lemma res_word : forall r err, (r = 0 \/ r = -1) -> -2^31 <= err < 2^31 ->
  Z_to_bv 64 (Z.lor (Z.land (Z.b2z (Z.land r 18446744073709551615 <? 1) + -1) 18446744073709551615)
                    (Z.land (Z.land (Z.b2z (0 <? Z.land (err + 5) 18446744073709551615) + -1) 18446744073709551615)
                            18446744073709551611))
  = Z_to_bv 64 (if r =? 0 then (if err =? -5 then -5 else 0) else -1).
Proof.
  intros r err Hr He. apply bv_eq. rewrite !Z_to_bv_unsigned. destruct Hr as [-> | ->].
  - destruct (Z.eqb_spec err (-5)) as [E|Ne]; [subst err; reflexivity|].
    assert (L : Z.land (err + 5) 18446744073709551615 = (err + 5) mod 2 ^ 64).
    { change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. }
    assert (P : 0 < (err + 5) mod 2 ^ 64).
    { destruct (Z_lt_dec (err + 5) 0).
      - rewrite <- (Z.mod_add (err + 5) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite L. replace (0 <? (err + 5) mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; exact P).
    reflexivity.
  - destruct (0 <? Z.land (err + 5) 18446744073709551615); reflexivity.
Qed.

Lemma fp_single : forall (L L' : N -> option block) b k a, L b = Some k -> L' b = Some k ->
  gz_blks_fp L' [b] a -> gz_blks_fp L [b] a.
Proof.
  intros L L' b k a Lk Lk' (b0 & k0 & [<-|[]] & Lk0 & Hk0). exists b, k0. split; [left; reflexivity|].
  rewrite Lk' in Lk0. injection Lk0 as <-. split; [exact Lk| exact Hk0].
Qed.

Lemma existsb_notin : forall (x : N) (F : list N), ~ In x F -> existsb (N.eqb x) F = false.
Proof.
  intros x F H. induction F as [|y F IH]; [reflexivity|]. cbn [existsb].
  destruct (N.eqb_spec x y) as [->|Ne]; [exfalso; apply H; left; reflexivity|].
  apply IH. intros Hi. apply H. right. exact Hi.
Qed.

Lemma nodup_cons_notin : forall {A} (x : A) (l : list A), NoDup (x :: l) -> ~ In x l.
Proof. intros A x l H Hi. inversion H as [|y l0 Hy Hl]; subst. exact (Hy (in_elem _ _ Hi)). Qed.

Lemma nodup_app_disj : forall {A} (l l' : list A) x, NoDup (l ++ l') -> In x l -> ~ In x l'.
Proof.
  intros A l l' x H. induction l as [|y l IH]; intros Hx; [destruct Hx|].
  inversion H as [|y' l0 Hy Hl]; subst. destruct Hx as [<-|Hx].
  - intros Hin. apply Hy. apply in_elem. apply in_or_app. right. exact Hin.
  - exact (IH Hl Hx).
Qed.

Lemma munch1w : forall (m m' : word -> option byte) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.
Lemma magree1 : forall (m m' : word -> option byte) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsS m m' ->
  DrvAgree.magree psegsS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

Lemma zliftS_run_eq : forall {A} (m m' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
Definition gzr_res_z (r err : Z) : Z := if r =? 0 then (if err =? -5 then -5 else 0) else -1.
Definition gzr_res (g : gzst) (r : Z) : Z := gzr_res_z r (gz_err g).
Definition gzr_k7 (g : gzst) (r : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (gzr_res g r)).
Definition gzr_k5 (g : gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_close hk (gz_fd g)) (fun r => gzr_k7 g r hk).
Definition gzr_k4 (g : gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ => gzr_k5 g hk).
Definition gzr_k3 (g : gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => gzr_k4 g hk).
Definition gzr_k2 (g : gzst) (bi : N) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ => gzr_k3 g hk).
Definition gzr_k1 (g : gzst) (bo bi : N) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ => gzr_k2 g bi hk).
Definition gzr_prog (g : gzst) (z : ZIface.zstrm) (s : InflateState.inflate_state) (bo bi : N) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzCloseM.gzc_strm_end hk (GzInf z s)) (fun _ => gzr_k1 g bo bi hk).

Definition msglog (g : gzst) : list ZHooksD.zev := match gz_msg_freed g with Some b => [ZHooksD.ZF b] | None => [] end.
Definition msg_blks (g : gzst) : list N := match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end.
Definition endlog (s : InflateState.inflate_state) : list ZHooksD.zev :=
  ZHooksD.ZF (InflateState.is_self_blk s) :: match InflateState.is_window_blk s with Some w => [ZHooksD.ZF w] | None => [] end.

Section Runs.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Variables (g : gzst) (r e' : Z) (sy' : SysState.sysS).
  Hypothesis SC : SysState.sys_close sy e (gz_fd g) = (r, e', sy').
  Lemma run_k7 : forall r0, gzr_k7 g r0 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r0, ZHooksS.mkGS t sc cf sy e ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using. intros r0. reflexivity. Qed.
  Lemma run_k5 : gzr_k5 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using SC. unfold gzr_k5, gzr_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma run_k4 : gzr_k4 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)] ++ l)).
  Proof using SC. unfold gzr_k4, gzr_k5, gzr_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma run_k3 : gzr_k3 g HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g) ++ l)).
  Proof using SC. unfold gzr_k3, gzr_k4, gzr_k5, gzr_k7, GzErrorS.gz_msg_free_h, msglog. destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity. Qed.
  Lemma run_k2 : forall bi, gzr_k2 g bi HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi]) ++ l)).
  Proof using SC.
    intros bi. unfold gzr_k2, gzr_k3, gzr_k4, gzr_k5, gzr_k7, GzErrorS.gz_msg_free_h, msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma run_k1 : forall bo bi, gzr_k1 g bo bi HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzr_res g r, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]) ++ l)).
  Proof using SC.
    intros bo bi. unfold gzr_k1, gzr_k2, gzr_k3, gzr_k4, gzr_k5, gzr_k7, GzErrorS.gz_msg_free_h, msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma run_msg : GzErrorS.gz_msg_free_h HK0 g (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e (msglog g ++ l)).
  Proof using. unfold GzErrorS.gz_msg_free_h, msglog. destruct (gz_msg_freed g); reflexivity. Qed.
  Lemma run_end : forall z s, Inflate.inflateStateCheck s = false ->
    GzCloseM.gzc_strm_end HK0 (GzInf z s) (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e (endlog s ++ l)).
  Proof using.
    intros z s ISC. unfold GzCloseM.gzc_strm_end, Inflate.inflateEnd_m, endlog. rewrite ISC.
    destruct (InflateState.is_window_blk s); reflexivity.
  Qed.

  Lemma run_prog_eq : forall z s bi si bo so, gz_size g <> 0 -> gz_strm g = GzInf z s -> Inflate.inflateStateCheck s = false ->
    gz_in g = Some (bi, si) -> gz_out g = Some (bo, so) ->
    GzCloseM.gzclose_r_m HK0 g (ZHooksS.mkGS t sc cf sy e l) = gzr_prog g z s bo bi HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros z s bi si bo so SZ EST ISC EIN EOUT.
    unfold GzCloseM.gzclose_r_m, gzr_prog, gzr_k1, gzr_k2, gzr_k3, gzr_k4, gzr_k5, gzr_k7, gzr_res,
      GzCloseM.gzc_strm_end, GzCloseM.gzc_free_buf, GzErrorS.gz_msg_free_h, Inflate.inflateEnd_m.
    rewrite EST, EIN, EOUT, ISC. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZ).
    destruct (InflateState.is_window_blk s); destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.

  Lemma run_prog0 : gz_size g = 0 ->
    GzCloseM.gzclose_r_m HK0 g (ZHooksS.mkGS t sc cf sy e l) = gzr_k3 g HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros SZ. unfold GzCloseM.gzclose_r_m, gzr_k3, gzr_k4, gzr_k5, gzr_k7, gzr_res, GzErrorS.gz_msg_free_h.
    rewrite SZ. destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
End Runs.

Lemma zseq_cps : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st
    (fun r s' ms' => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
  apply (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st
           (fun r s' ms' => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms')
           Q ms H1 H2 H3).
  intros d1 s1' ms1 H. exact H.
Qed.

Lemma blk_eq_dec : forall x y : block, {x = y} + {x <> y}.
Proof.
  intros [[[[c1 o1] q1] a1] s1] [[[[c2 o2] q2] a2] s2].
  destruct (N.eq_dec c1 c2), (Z.eq_dec o1 o2), (Z.eq_dec q1 q2), (Z.eq_dec a1 a2), (Z.eq_dec s1 s2);
    first [left; subst; reflexivity| right; intros H; injection H; intros; congruence].
Qed.

Section GzCloseKit.
  Context {rc : runConstT}.

  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> gzst -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.

  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Lemma TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using TLSB0. intros i Hi. unfold GzCallP.GZ_TLS_BELOW in TLSB0. lia. Qed.

  Lemma cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DrvAgree.magree psegsS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    Frame.wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp - k) ->
    (bv_unsigned sp - k) mod 16 = 0 -> bv_unsigned ra2 mod 2 = 0 ->
    cpre D' TICKS' m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc lo B.
  Proof using GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0.
    intros D TICKS k D' TICKS' m m1 st d LB LBL ra ra2 sp tp fc lo B Hk HD' HDk HT Hpre Uq MA WM MI1 ST1 S16 RA2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (HA0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc); lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre. rewrite USP.
    split; [split|].
    - apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM). intros x Hx. apply Uq. lia.
    - split; [exact HL|]. split; [exact HND|].
      split; [apply (GZ_RAUXV_FRAME m m1 B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [lia|].
      split.
      { unfold TrampSysStmt.sys_pre. rewrite USP.
        split; [apply (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TrampSysStmt.errno_pre. rewrite USP.
        split; [apply (DrvAgree.rw_cells_magree psegsS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
        split; lia. }
      split; [apply (GZ_SCHED_FRAME m m1 d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      split; [exact HATOP| exact HBRK].
    - split; [exact HTPe|]. split; [exact S16|]. split; [exact RA2|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [apply (GZ_PRELRO_FRAME m m1 HPRL WM); intros x Hx; apply Uq; lia|].
      split.
      { destruct HLOC as (H48 & L & c & RL & RC & ROM). split; [exact H48|].
        destruct RC as (RCw & RC0 & RC8 & _).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length [C8 c] RCw) in RC8.
        cbn [cells_size csize] in RC8.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite Mem.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.

  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.

  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

  Hypothesis GZ_RPRES_BLK : GzCallP.GZ_RPRES_BLK psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.

  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells psegsS m1 S cs -> rw_cells psegsS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

  Lemma keep_blk : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsS m1 A cs -> rw_cells psegsS m2 A cs.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DrvAgree.rw_cells_magree psegsS (fun a => GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

  Lemma msg_ok_keep : forall (st : PState) (LB LBL1 : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B : Z) (L1 L2 : N -> option block)
      (g : gzst) (ma : Z),
    cpost sp' tp LB LBL1 X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL1) m1 -> tp = Z_to_bv 64 RATPS ->
    msg_ok psegsS m1 L1 g ma ->
    (forall b s k, gz_msg g = GzMsg b s -> L1 b = Some k ->
       L2 b = Some k /\ In k LBL1 /\ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> ~ X a)) ->
    msg_ok psegsS m2 L2 g ma.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL1 sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B L1 L2 g ma CPk RH HTP MO H.
    unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:EM; [exact MO|].
    destruct MO as (HE & (k & Lk & Ak & Sk) & C).
    destruct (H b s k eq_refl Lk) as (L2k & Ik & NX).
    split; [exact HE|]. split; [exists k; split; [exact L2k| split; [exact Ak| exact Sk]]|].
    apply (keep_blk st LB LBL1 sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B ma _ CPk RH HTP); [| exact C].
    intros a Ha. cbn [cells_size csize] in Ha. split.
    - exists k. split; [apply in_or_app; right; exact Ik| lia].
    - apply NX. lia.
  Qed.

  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.

  Lemma blk_disj : forall st LB m k1 k2, RHEAP st LB m -> In k1 LB -> In k2 LB -> blk_id k1 <> blk_id k2 ->
    forall a, blk_addr k1 <= a < blk_addr k1 + blk_size k1 -> ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2).
  Proof using GZ_RHEAP_DISJ. intros st LB m k1 k2 HR I1 I2 NE a H1 H2. destruct (GZ_RHEAP_DISJ st LB m k1 k2 HR I1 I2 NE); lia. Qed.

  Lemma frame_not_xsys : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 32 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Lemma GZ_RHEAP_TLS : forall st LB m i, RHEAP st LB m -> 0 <= i < 8 ->
    ~ GzCallP.gz_in_blks LB (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).
  Proof using GZ_RHEAP_TLS0. intros st LB m i HR Hi HB. exact (GZ_RHEAP_TLS0 st LB m _ HR HB ltac:(lia)). Qed.

  Lemma pre_k : forall (D' TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra RA2 sp tp : word) (fc : bv 32)
      (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    0 <= D' -> D' + 32 <= GzCloseS.GZCLOSE_STACK_S -> TICKS' <= GzCloseM.GZCLOSE_TICKS_S ->
    cpre GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    stk psegsS m1 lo (bv_unsigned sp - 32) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc1 lo B.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros D' TICKS' m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 HD0 HD1 HT PRE P1 X1B S1 C1 A1 STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp. exact (GZ_RHEAP_TLS st _ m i HR Hi HB). }
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S
                  m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
      replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HSP16. }
    apply (cpre_lower GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S 32 D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [lia| exact HD0| lia| exact HT| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply Frame.wmono_refl| exact MI1| exact STK| exact S16| exact RA2E].
  Qed.

  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsS AddrPS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsS AddrPS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrPS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc AddrPS.d_fabsent RATPS.

  Lemma tsys_cpost : forall (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (ra sp' tp : word) (fc : bv 32)
      (lo B : Z),
    cpre 16 0 m st d LB LBL ra sp' tp fc lo B ->
    Frame.munch ([(bv_unsigned sp' - 16, bv_unsigned sp');
                  (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)]
                 ++ [TrampSysStmt.errno_ivl tp]) m m' ->
    Frame.wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp') ->
    TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
    rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
    DState.d_blocks d' = DState.d_blocks d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d ->
    cpost sp' tp LB LBL (fun _ => False) lo m st d' m' LBL fc B.
  Proof using GZ_RAUXV_TSYS GZ_RHEAP_BELOW GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TSYS_BELOW.
    intros m m' st d d' LB LBL ra sp' tp fc lo B PRE MU WM MI' ST' SC' EC' DB DS DA DC.
    destruct PRE as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK) &
                     (HTP & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS)).
    destruct HSYSP as (_ & _ & LOD & _ & SAP & _). destruct HERRP as (_ & EAP & EAP2).
    pose proof (@ATOP_lo rc) as HA0.
    assert (OUT : forall x : word, ~ (bv_unsigned sp' - 16 <= bv_unsigned x < bv_unsigned sp') ->
                    ~ GzCallP.gz_tsys AddrPS.d_fabsent tp (bv_unsigned x) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [Frame.outside TrampSysStmt.errno_ivl app fst snd].
      unfold GzCallP.gz_tsys in H2. repeat split; try lia; try exact I. }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost. rewrite DB, DA.
    split; [split|].
    - exact MI'.
    - split; [exact ST'|].
      split.
      { apply (GZ_RAUXV_TSYS st (LB ++ LBL) m m' B HAUX HR WM). intros x [(Hx & _ & Ht)|Hx]; [apply OUT; [lia| subst tp; exact Ht]|].
        apply OUT; [lia|]. subst tp. intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
      split.
      { apply (GZ_RHEAP_TSYS st (LB ++ LBL) m m' HR WM). intros x Hx _ Ht. apply OUT; [lia| subst tp; exact Ht]. }
      split; [exact HL|].
      split.
      { apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp') _ m m' HATOP BLW WM).
        intros x Hx HX. apply OUT; [lia|]. intros Ht. apply HX. right. unfold GzCallP.gz_xsys, GzCallP.gz_tsys in *.
        destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
      split; [exact SC'|]. split; [exact EC'|].
      split.
      { apply (GZ_SCHED_DSTATE m' d d'); [| exact DS| exact DA| exact DC].
        apply (GZ_SCHED_FRAME m m' d HSCH WM). intros x Hx. apply OUT.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia.
        - subst tp. exact (GZ_SCHED_APART_TSYS _ Hx). }
      intros k Hk. left. exact Hk.
    - split; [exact (conj HFRM HBRK)|]. split; [exact HND| exact HIDS].
  Qed.

  Lemma close_evt : TrampSysStmtS.tramp_sys_close_stmtS ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (errv : word) (fd lo r e' : Z) (s' : SysState.sysS),
    TrampSysStmt.sys_pre psegsS AddrPS.d_fabsent 16 m s sp tp lo ->
    TrampSysStmt.errno_pre psegsS AddrPS.d_fabsent 16 m sp tp errv ->
    a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 ->
    SysState.sys_close s (bv_unsigned errv) fd = (r, e', s') ->
    evt psegsS (TrampSysStmt.sys_post psegsS AddrPS.d_fabsent 16 [TrampSysStmt.errno_ivl tp]
                   (fun m' => TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m' s'
                              /\ rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_tramp_sys_close) fc None m (seg_rom psegsS)).
  Proof using.
    intros HCL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd lo r e' s'
      SP EP A0 FR SCx.
    pose proof (HCL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd lo
                  SP EP A0 FR) as HC.
    rewrite SCx in HC. exact HC.
  Qed.

  Lemma tls_ok : forall (st : PState) (LB : list block) (m : mem) (tp : word) (X : Z -> Prop),
    RHEAP st LB m -> tp = Z_to_bv 64 RATPS -> (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof using GZ_RHEAP_TLS0. intros st LB m tp X HR HTP XB i Hi HX. subst tp. exact (GZ_RHEAP_TLS st LB m i HR Hi (XB _ HX)). Qed.

  Lemma not_owned_fp : forall L g p bl a, gz_apart L g p -> (forall b, In b bl -> In b (gz_owned g)) ->
    p <= a < p + 248 -> ~ gz_blks_fp L bl a.
  Proof using. intros L g p bl a AP H Ha (b & k & Hb & Lk & Hk). destruct (AP b k (H b Hb) Lk); lia. Qed.

  Lemma inv_init : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (m1 : mem),
    32 <= D -> cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 -> mem_inv psegsS m1 ->
    stk psegsS m1 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI ST.
    exact (GzDpostSeqP.gz_call_post_frame psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
             D TICKS m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 32) m1 (fun _ => False) PRE ltac:(lia) MU WM MI ST).
  Qed.

  Lemma inv_extend : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    32 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL1 Xk lo m1 st2 d2 m2 LBL2 fc2 B ->
    stk psegsS m2 (bv_unsigned sp - 32) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A1 P2 STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _ & _ & _ & _ & _ & _ & HAT & _ & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D TICKS m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GzDpostSeqP.gz_call_post_seq psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - 32)) tp lo B m1 m2 m2 Xk Xk st2 d2 LBL2
                  fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) P2
                  (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GzDpostSeqP.gz_dpost_trans psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

  Variables (FREE_STACK_P IEND_STACK_P GZERROR_STACK_P : Z).
  Hypothesis HDFR : 0 <= FREE_STACK_P /\ FREE_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDIE : 0 <= IEND_STACK_P /\ IEND_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDGE : 0 <= GZERROR_STACK_P /\ GZERROR_STACK_P + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_P.
  Hypothesis HIEND : @GzCloseCalleeS.iend_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS gz_infrep AddrPS.f_inflateEnd IEND_STACK_P.
  Hypothesis HGERR : @GzCloseCalleeS.gz_error_null_spec_zS_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS RATPS prelro0S bmapS AddrPS.f_gz_error GZERROR_STACK_P (fun p => 0 < p /\ p mod 8 = 0).
  Hypothesis HCLOSE : TrampSysStmtS.tramp_sys_close_stmtS.

  Hypothesis RHINV_BUFS : forall m L p g, gz_rhinv m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false.

  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.

  Hypothesis GZ_BMAP_LOOKUP : forall bl LBL x k, lbl_relS bl LBL -> bmapS bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.

  Lemma lc_step : forall (d : DS) (LBL0 LBL LBL' : list block) (F : list N) (L : N -> option block) (blks : list N),
    (forall k, In k LBL -> (forall b, In b F -> bmapS (DState.d_blocks d) LBL b <> Some k) -> In k LBL') ->
    (forall b k, In b F -> bmapS (DState.d_blocks d) LBL b = Some k -> In b blks /\ L b = Some k) ->
    (forall k, In k LBL0 -> In k LBL \/ exists b, In b blks /\ L b = Some k) ->
    forall k, In k LBL0 -> In k LBL' \/ exists b, In b blks /\ L b = Some k.
  Proof using.
    intros d LBL0 LBL LBL' F L blks LS IMG LC k Hk.
    destruct (LC k Hk) as [Ik | EX]; [| right; exact EX].
    assert (DEC : forall b, {bmapS (DState.d_blocks d) LBL b = Some k} + {~ bmapS (DState.d_blocks d) LBL b = Some k}).
    { intros b. destruct (bmapS (DState.d_blocks d) LBL b) as [k'|].
      - destruct (blk_eq_dec k' k) as [<-|NE]; [left; reflexivity| right; intros H; injection H; exact NE].
      - right; discriminate. }
    destruct (Stdlib.Lists.List.Exists_dec _ F DEC) as [EX|NEX].
    - apply Stdlib.Lists.List.Exists_exists in EX. destruct EX as (b & Hb & Lb). right. exists b. exact (IMG b k Hb Lb).
    - left. apply (LS k Ik). intros b Hb Lb. apply NEX. apply Stdlib.Lists.List.Exists_exists. exists b. split; assumption.
  Qed.

  Lemma cpost_weaken : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> X' a) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_WEAKEN.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) XX.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) m m').
    { apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ _ _ RP); [lia| intros b Hb; exact Hb|].
      intros a [H|H]; [left; exact (XX a H)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right; intros a Ha; exact (XX a (H a Ha))]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.

  Local Ltac kb_keep CPk RHk HTP H H2 m' SELFIN AP OWN :=
    let T := type of H in
    match T with rw_cells ?segs ?mm ?A ?cs =>
        assert (H2 : rw_cells segs m' A cs)
          by (apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ A cs CPk RHk HTP); [| exact H];
              intros a Hza; cbn [cells_size csize] in Hza; split;
              [apply SELFIN; lia| intros Hx; repeat destruct Hx as [Hx|Hx];
               first [exact (not_owned_fp _ _ _ _ a AP OWN ltac:(lia) Hx)| lia]])
    end.

  Local Ltac kb_keep1 CPk RHk HTP H H2 m' SELFIN AP Lk BK OWN :=
    let T := type of H in
    match T with rw_cells ?segs ?mm ?A ?cs =>
        assert (H2 : rw_cells segs m' A cs)
          by (apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ A cs CPk RHk HTP); [| exact H];
              intros a Hza; cbn [cells_size csize] in Hza; split;
              [apply SELFIN; lia| intros Hx; apply (fp_single _ _ _ _ a Lk BK) in Hx;
               exact (not_owned_fp _ _ _ _ a AP OWN ltac:(lia) Hx)])
    end.
End GzCloseKit.
