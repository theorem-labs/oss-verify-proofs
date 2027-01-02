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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzOpenS TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseLeafPfU.
Import ListNotations.
Open Scope Z_scope.

Local Ltac to_evtU :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma gzrep_fieldsU : forall gz_defrep gz_infrep m L p g, gzrep psegsUS gz_defrep gz_infrep m L p g ->
  exists pa ma ia oa : Z,
    rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsUS m (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]
    /\ rw_cells psegsUS m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells psegsUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsUS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsUS m (p + 56) [C8 (Z_to_bv 64 oa)]
    /\ rw_cells psegsUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsUS m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ blk_is L (gz_self g) p 248 /\ gz_ranges g /\ gz_apart L g p
    /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None).
Proof.
  intros gz_defrep gz_infrep m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
  exists pa, ma, ia, oa.
  unfold gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                   c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 24) [c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g)] _)) in CL.
  destruct CL as [C24 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 44) [c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 48) [c8 ia; c8 oa] _)) in CL.
  destruct CL as [C48 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 64)
           [c4 (gz_direct g); c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
            c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
            c4 (gz_level g); c4 (gz_strategy g);
            c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn); c8 (gz_skip g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 64 + Z.of_nat (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + (8 + 0))))))))))))) with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 120) [c4 (gz_err g)] _)) in CL.
  destruct CL as [C120 CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 124) [CB 4 pad2] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 128) [c8 ma] _)) in CL.
  destruct CL as [C128 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 24) [c4 (gz_mode g)] [c4 (gz_fd g); c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CMD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 24 + Z.of_nat (4 + 0)) with (p + 28) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 28) [c4 (gz_fd g)] [c8 pa; c4 (gz_size g)])) in C24.
  destruct C24 as [CFD C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 28 + Z.of_nat (4 + 0)) with (p + 32) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 32) [c8 pa] [c4 (gz_size g)])) in C24.
  destruct C24 as [CPA C24]. cbn [cells_size csize c4 c8] in C24.
  replace (p + 32 + Z.of_nat (8 + 0)) with (p + 40) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 48) [c8 ia] [c8 oa])) in C48.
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
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' ->
  DrvAgree.magree psegsUS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

 
Lemma zliftS_run_eq : forall {A} (m m' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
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
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st
    (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
  apply (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsUS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st
           (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms')
           Q ms H1 H2 H3).
  intros d1 s1' ms1 H. exact H.
Qed.

 
Lemma blk_eq_dec : forall x y : block, {x = y} + {x <> y}.
Proof.
  intros [[[[c1 o1] q1] a1] s1] [[[[c2 o2] q2] a2] s2].
  destruct (N.eq_dec c1 c2), (Z.eq_dec o1 o2), (Z.eq_dec q1 q2), (Z.eq_dec a1 a2), (Z.eq_dec s1 s2);
    first [left; subst; reflexivity| right; intros H; injection H; intros; congruence].
Qed.

Section GzCloseRWalk.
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
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  

  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Lemma TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using TLSB0. intros i Hi. unfold GzCallP.GZ_TLS_BELOW in TLSB0. lia. Qed.

  

  Lemma cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp - k) ->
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
        split; [apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TrampSysStmt.errno_pre. rewrite USP.
        split; [apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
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
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite Mem.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.

  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.

   
  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsUS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

  Hypothesis GZ_RPRES_BLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.

   
  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    rw_cells psegsUS m1 S cs -> rw_cells psegsUS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma keep_blk : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsUS m1 A cs -> rw_cells psegsUS m2 A cs.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DrvAgree.rw_cells_magree psegsUS (fun a => GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

   
  Lemma msg_ok_keep : forall (st : PState) (LB LBL1 : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B : Z) (L1 L2 : N -> option block)
      (g : gzst) (ma : Z),
    cpost sp' tp LB LBL1 X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL1) m1 -> tp = Z_to_bv 64 RATPS ->
    msg_ok psegsUS m1 L1 g ma ->
    (forall b s k, gz_msg g = GzMsg b s -> L1 b = Some k ->
       L2 b = Some k /\ In k LBL1 /\ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> ~ X a)) ->
    msg_ok psegsUS m2 L2 g ma.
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
    forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a.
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
    stk psegsUS m1 lo (bv_unsigned sp - 32) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc1 lo B.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros D' TICKS' m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 HD0 HD1 HT PRE P1 X1B S1 C1 A1 STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp. exact (GZ_RHEAP_TLS st _ m i HR Hi HB). }
    pose proof (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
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

   
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsUS AddrUS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsUS AddrUS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrUS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc AddrUS.d_fabsent RATPS.

  

  Lemma tsys_cpost : forall (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (ra sp' tp : word) (fc : bv 32)
      (lo B : Z),
    cpre 16 0 m st d LB LBL ra sp' tp fc lo B ->
    Frame.munch ([(bv_unsigned sp' - 16, bv_unsigned sp');
                  (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)]
                 ++ [TrampSysStmt.errno_ivl tp]) m m' ->
    Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp') ->
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
    rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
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
                    ~ GzCallP.gz_tsys AddrUS.d_fabsent tp (bv_unsigned x) -> m' x = m x).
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

   
  Lemma close_evt : TrampSysStmtSU.tramp_sys_closeSU_stmt ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (errv : word) (fd lo r e' : Z) (s' : SysState.sysS),
    TrampSysStmt.sys_pre psegsUS AddrUS.d_fabsent 16 m s sp tp lo ->
    TrampSysStmt.errno_pre psegsUS AddrUS.d_fabsent 16 m sp tp errv ->
    a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 ->
    SysState.sys_close s (bv_unsigned errv) fd = (r, e', s') ->
    evt psegsUS (TrampSysStmt.sys_post psegsUS AddrUS.d_fabsent 16 [TrampSysStmt.errno_ivl tp]
                   (fun m' => TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' s'
                              /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_tramp_sys_close) fc None m (seg_rom psegsUS)).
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
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    stk psegsUS m1 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI ST.
    exact (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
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
    stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A1 P2 STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _ & _ & _ & _ & _ & _ & HAT & _ & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D TICKS m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GzDpostSeqP.gz_call_post_seq psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - 32)) tp lo B m1 m2 m2 Xk Xk st2 d2 LBL2
                  fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) P2
                  (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

  

  Variables (FREE_STACK_SU IEND_STACK_SU GZERROR_STACK_SU : Z).
  Hypothesis HDFR : 0 <= FREE_STACK_SU /\ FREE_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDIE : 0 <= IEND_STACK_SU /\ IEND_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDGE : 0 <= GZERROR_STACK_SU /\ GZERROR_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrUS.f_free FREE_STACK_SU.
  Hypothesis HIEND : @GzCloseCalleeS.iend_gz_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS gz_infrep AddrUS.f_inflateEnd IEND_STACK_SU.
  Hypothesis HGERR : @GzCloseCalleeS.gz_error_null_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS RATPS prelro0S bmapS AddrUS.f_gz_error GZERROR_STACK_SU (fun p => 0 < p /\ p mod 8 = 0).
  Hypothesis HCLOSE : TrampSysStmtSU.tramp_sys_closeSU_stmt.
   
  Hypothesis RHINV_BUFS : forall m L p g, gz_rhinv m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false.
   
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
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
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m').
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




  

  Lemma gzr_tail : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B : Z)
      (ra3 t03 t13 t23 s03 s13 a13 a23 a33 a43 a53 a63 a73 s23 t33 t43 t53 t63 pc : word) (F3 : bvmap 5 word)
      (fc3 : bv 32) (m4 : mem) (st3 : PState) (d3 : DS) (LBL3 : list block) (X3 : Z -> Prop)
      (kS kp : block) (pa ma r e' : Z) (sy' : SysState.sysS),
    pc = Z_to_bv 64 (AddrUS.f_gzclose_r + 96) ->
    0 < p -> p mod 8 = 0 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 ->
    cpre GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    gz_apart (GzCloseS.gzc_L bmapS d LBL) g p ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> GzCloseS.gzc_L bmapS d LBL b1 = Some k1 ->
       GzCloseS.gzc_L bmapS d LBL b2 = Some k2 -> blk_id k1 = blk_id k2 -> b1 = b2) ->
    bmapS (DState.d_blocks d) LBL (gz_self g) = Some kS -> blk_addr kS = p -> 248 <= blk_size kS -> In kS LBL ->
    bmapS (DState.d_blocks d) LBL (gz_path_blk g) = Some kp -> blk_addr kp = pa -> In kp LBL ->
    SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) = (r, e', sy') ->
    cpost sp tp LB LBL X3 lo m st3 d3 m4 LBL3 fc3 B ->
    (forall a, X3 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall a, X3 a -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                       \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a) ->
    (forall k, In k LBL -> In k LBL3 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k) ->
    DState.d_t d3 = DState.d_t d -> DState.d_alloc_n d3 = DState.d_alloc_n d ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    rw_cells psegsUS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsUS m4 lo (bv_unsigned sp - 32) ->
    rw_cells psegsUS m4 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ->
    rw_cells psegsUS m4 (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells psegsUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ->
    rw_cells psegsUS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    msg_ok psegsUS m4 (bmapS (DState.d_blocks d3) LBL3) g ma ->
    GzCloseCalleeS.ids_listed bmapS d3 LBL3 (GzCloseCalleeS.msg_frees g) ->
    (forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL
        /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)) ->
    bmapS (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp -> In kp LBL3 ->
    ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d3) <> None ->
    bmapS (DState.d_blocks d3) LBL3 (gz_self g) = Some kS -> In kS LBL3 ->
    ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d3) <> None ->
    ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g) -> ~ In (gz_self g) (GzCloseCalleeS.msg_frees g) ->
    gz_self g <> gz_path_blk g ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzr_k3 g hk) d3) st3
      (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t03 t13 t23 s03 s13 (Z_to_bv 64 p) a13 a23 a33 a43 a53 a63
               a73 s23 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 pc fc3 None m4 (seg_rom psegsUS)).
  Proof using GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RAUXV_TSYS GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RPRES_BLK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TLS_CLIENT GZ_TSYS_BELOW HCLOSE HDFR HDGE HDIE HFREE HGERR TLSB0 gz_defrep.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B
      ra3 t03 t13 t23 s03 s13 a13 a23 a33 a43 a53 a63 a73 s23 t33 t43 t53 t63 pc F3 fc3 m4 st3 d3 LBL3 X3 kS kp pa ma r e' sy'
      HPC Hp Hal ERR FDR CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV3 XB3 XF3 LC3 DT3 DA3 DS3 DC3 FR4 STKc3
      CFD4 CPA4 C1204 C1284 MSG4 MFL MSGF3 BKp3 Ikp3 LKp3 BKS3 IkS3 LKS3 P_NM S_NM SNEP.
    subst pc.
    let x := eval vm_compute in (AddrUS.f_gzclose_r + 96) in change (AddrUS.f_gzclose_r + 96) with x.
    destruct ERR as (ER0 & ER1). destruct FDR as (FD0 & FD1).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof CP as CPx. destruct CPx as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & (HTP & _)).
    assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    assert (SPM : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    assert (BLW : forall k, In k LBL -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
    { intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Hk))) as (B0 & _ & B1).
      split; lia. }
    assert (SB : p + 248 <= ATOP) by (destruct (BLW kS IkS); lia).
    assert (SELF_IN : In (gz_self g) (gz_blks g)) by (left; reflexivity).
    assert (PATH_IN : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
    assert (SELFIN : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS| lia]. }
    assert (SELFIN3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL3) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS3| lia]. }
    destruct (BLW kp Ikp) as (BP0 & BP1).
    pose proof (proj1 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m kp HRH (in_or_app _ _ _ (or_intror Ikp))))) as BP2.
    pose proof INV3 as INV3'. destruct INV3' as ((_ & _ & _ & RH4 & _) & _).
    

    to_evtU. zstep. rewrite (sx32_small (gz_err g) ltac:(lia)).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    unfold gzr_k3. cbv beta.
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)]).
    { exact (run_msg _ _ _ _ _ [] g). }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT3.
      exact (run_k4 _ _ _ _ _ l g r e' sy' SC). }
    eapply implM_mono.
    { eapply HGERR with (LB := LB) (LBL := LBL3) (lo := lo) (B := B) (p := p) (g := g) (ma := ma).
      - rewrite unsigned_lit by lia. reflexivity.
      - split; [exact Hp| exact Hal].
      - rewrite unsigned_lit by lia. reflexivity.
      - rewrite unsigned_lit by lia. reflexivity.
      - exact C1204.
      - lia.
      - exact C1284.
      - exact MSG4.
      - exists kS. split; [exact IkS3|]. split; [exact AkS| exact SkS].
      - intros bq sq kq EQ LQ. destruct (MSGF3 bq sq EQ) as (km & Lkm & _ & BKm3 & OWNm & _).
        rewrite BKm3 in LQ. injection LQ as <-. exact (AP bq km OWNm Lkm).
      - exact MFL.
      - rewrite SPM.
        eapply (pre_k GZERROR_STACK_SU GzOpenS.GZERROR_TICKS m st d LB LBL ra _ sp tp fc lo B _ st3 d3 m4 LBL3 fc3);
          [exact (proj1 HDGE)| exact (proj2 HDGE)| unfold GzOpenS.GZERROR_TICKS, GzCloseM.GZCLOSE_TICKS_S; lia| exact CP|
           exact INV3| exact XB3| exact DS3| exact DC3| exact DA3| exact STKc3| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u4 d4] st4 ms4 (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                           & F4 & fc4 & m5 & LBL4 & E4 & CP4 & FP4 & (C120z & C128z)).
    subst ms4. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP4 as (DE4 & LK4 & LS4 & BK4).
    assert (DT4 : DState.d_t d4 = DState.d_t d) by (rewrite DE4; exact DT3).
    assert (DA4 : DState.d_alloc_n d4 = DState.d_alloc_n d) by (rewrite DE4; exact DA3).
    assert (DS4 : DState.d_sched32 d4 = DState.d_sched32 d) by (rewrite DE4; exact DS3).
    assert (DC4 : DState.d_cfg d4 = DState.d_cfg d) by (rewrite DE4; exact DC3).
     
    assert (GEX : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a ->
              (p + 120 <= a < p + 124) \/ (p + 128 <= a < p + 136)
              \/ (exists km, In km LBL /\ blk_addr km <= a < blk_addr km + blk_size km
                             /\ (blk_addr km + blk_size km <= p \/ p + 248 <= blk_addr km))).
    { intros a [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [left; exact H| right; left; exact H|].
      subst b'. right; right. unfold gz_msg_freed in EF. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst bm.
      destruct (MSGF3 b sm eq_refl) as (km & Lkm & Ikm & BKm3 & OWNm & _).
      rewrite BKm3 in Lk. injection Lk as <-. exists km. split; [exact Ikm|]. split; [exact Hk|].
      exact (AP b km OWNm Lkm). }
     
    assert (GEXF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a ->
              GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a).
    { intros a [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [left; lia| left; lia|].
      subst b'. right. unfold gz_msg_freed in EF. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR) eqn:EME; [discriminate|]. injection EF as Eb. subst bm.
      destruct (MSGF3 b sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
      rewrite BKm3 in Lk. injection Lk as <-. exists b, km. split; [exact BM_IN|].
      split; [| split; [exact Lkm| exact Hk]].
      intros E. apply S_NM. unfold GzCloseCalleeS.msg_frees, gz_msg_freed. rewrite EMSG, EME. left. exact E. }
    rewrite SPM in CP4.
    assert (FR5 : rw_cells psegsUS m5 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 USP); [| exact FR4]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & _)]]; [lia| lia|]. destruct (BLW km Ikm). lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK5 : stk psegsUS m5 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m5 _ _ FR5) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV3 XB3
                  (tls_ok _ _ _ _ _ HRH HTP XB3) DS3 DC3 DA3 CP4 STK5) as INV4.
    assert (CFD5 : rw_cells psegsUS m5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]).
    { apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 RH4 HTP); [| exact CFD4]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [apply SELFIN3; lia|]. intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & HA)]]; lia. }
    assert (CPA5 : rw_cells psegsUS m5 (p + 32) [C8 (Z_to_bv 64 pa)]).
    { apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 RH4 HTP); [| exact CPA4]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [apply SELFIN3; lia|]. intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & HA)]]; lia. }
    assert (XB4 : forall a, (X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB3 a H)|]. destruct (GEX a H) as [H1|[H1|(km & Ikm & Hk & _)]].
      - apply SELFIN. lia.
      - apply SELFIN. lia.
      - exists km. split; [apply in_or_app; right; exact Ikm| exact Hk]. }
    assert (XF4 : forall a, (X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [H|H]; [exact (XF3 a H)| left; exact (GEXF a H)]. }
    assert (LC4 : forall k, In k LBL -> In k LBL4 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d3 LBL LBL3 LBL4 (GzCloseCalleeS.msg_frees g) _ _ LS4 _ LC3).
      intros b k Hb Lb. unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb|]. destruct Hb as [<-|[]].
      destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN). rewrite BKm3 in Lb. injection Lb as <-.
      split; [exact BM_IN| exact Lkm]. }
    pose proof CP4 as CP4'. destruct CP4' as ((_ & STKc4 & _) & _). rewrite USP in STKc4.
     
    assert (BKp4 : bmapS (DState.d_blocks d4) LBL4 (gz_path_blk g) = Some kp) by exact (BK4 _ kp P_NM BKp3).
    assert (Ikp4 : In kp LBL4).
    { apply (LS4 kp Ikp3). intros b' Hb' Lb'. apply P_NM.
      assert (E' : b' = gz_path_blk g).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb'. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb'|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb'|]. destruct Hb' as [<-|[]].
        destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
        rewrite BKm3 in Lb'. injection Lb' as <-. exact (HINJ bm _ km km BM_IN PATH_IN Lkm Lkp eq_refl). }
      rewrite E' in Hb'. exact Hb'. }
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzr_k4. cbv beta.
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g)]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT4.
      exact (run_k5 _ _ _ _ _ l g r e' sy' SC). }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL4) (lo := lo) (B := B) (b := gz_path_blk g) (k := kp).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK4, (existsb_notin _ _ P_NM). exact LKp3.
          * exists kp. split; [exact BKp4| exact Ikp4].
      - exact BKp4.
      - rewrite unsigned_lit by lia. symmetry. exact Akp.
      - rewrite SPM.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ st4 d4 m5 LBL4 fc4);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP| exact INV4| exact XB4|
           exact DS4| exact DC4| exact DA4| exact STKc4| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u5 d5] st5 ms5 (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                           & F5 & fc5 & m6 & LBL5 & E5 & CP5 & FP5 & _).
    subst ms5. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP5 as (DE5 & LK5 & LS5 & BK5).
    assert (DT5 : DState.d_t d5 = DState.d_t d) by (rewrite DE5; exact DT4).
    assert (DA5 : DState.d_alloc_n d5 = DState.d_alloc_n d) by (rewrite DE5; exact DA4).
    assert (DS5 : DState.d_sched32 d5 = DState.d_sched32 d) by (rewrite DE5; exact DS4).
    assert (DC5 : DState.d_cfg d5 = DState.d_cfg d) by (rewrite DE5; exact DC4).
    assert (OWNp : forall x, In x [gz_path_blk g] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_path g)).
    rewrite SPM in CP5.
    assert (FR6 : rw_cells psegsUS m6 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP5 USP); [| exact FR5]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a Lkp BKp4) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lkp in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK6 : stk psegsUS m6 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m6 _ _ FR6) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV4 XB4
                  (tls_ok _ _ _ _ _ HRH HTP XB4) DS4 DC4 DA4 CP5 STK6) as INV5.
    pose proof CP4 as CP4''. destruct CP4'' as ((_ & _ & _ & RH5 & _) & _).
    assert (IkS4 : In kS LBL4).
    { apply (LS4 kS IkS3). intros b' Hb' Lb'. apply S_NM.
      assert (E' : b' = gz_self g).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb'. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb'|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb'|]. destruct Hb' as [<-|[]].
        destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
        rewrite BKm3 in Lb'. injection Lb' as <-. exact (HINJ bm _ km km BM_IN SELF_IN Lkm LkS eq_refl). }
      rewrite E' in Hb'. exact Hb'. }
    assert (SELFIN4 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL4) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS4| lia]. }
    kb_keep1 CP5 RH5 HTP CFD5 CFD6 m6 SELFIN4 AP Lkp BKp4 OWNp.
    assert (XB5 : forall a, ((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB4 a H)|]. apply (fp_single _ _ _ _ a Lkp BKp4) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lkp in Lk. injection Lk as <-.
      exists kp. split; [apply in_or_app; right; exact Ikp| exact Hk]. }
    assert (XF5 : forall a, ((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [H|H]; [exact (XF4 a H)|]. apply (fp_single _ _ _ _ a Lkp BKp4) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). left. right. exists (gz_path_blk g), k.
      split; [exact PATH_IN|]. split; [intros E; exact (SNEP (eq_sym E))|]. split; [exact Lk| exact Hk]. }
    assert (LC5 : forall k, In k LBL -> In k LBL5 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d4 LBL LBL4 LBL5 [gz_path_blk g] _ _ LS5 _ LC4).
      intros b k [<-|[]] Lb. rewrite BKp4 in Lb. injection Lb as <-. split; [exact PATH_IN| exact Lkp]. }
    pose proof CP5 as CP5'. destruct CP5' as ((_ & STKc5 & _) & _). rewrite USP in STKc5.
     
    to_evtU. zstep. rewrite (sx32_small (gz_fd g) ltac:(lia)). zstep. apply evt_done.
    unfold gzr_k5. cbv beta.
    assert (RUNC : ZHooksS.gh_close HK0 (gz_fd g) (ZHooksS.gs0 d5)
                   = Prog.MRet (r, ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { cbn [ZHooksS.gh_close ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite DT5, SC. reflexivity. }
    eapply zseq_cps with (l2 := [ZHooksD.ZF (gz_self g)]).
    { exact RUNC. }
    { intros l. exact (run_k7 _ _ _ _ _ l g r). }
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS Z ZHooksD.G0
                    (fun hk => ZHooksS.gh_close hk (gz_fd g)) d5 r _ st5 _ _ RUNC)).
    cbn [ZHooksS.gs_log rev ZHooksD.replayD].
    match goal with |- implM _ _ _ ?Q ?ms =>
      change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit
                (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])))
                (fun _ => DslMonad.retD r) d5) st5 Q ms) end.
    apply ZcLift.implMD_modify_l.
     
    assert (CPC : cpre 16 0 m6 st5 d5 LB LBL5 ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc5 lo B).
    { pose proof CP as CPq. destruct CPq as (_ & (_ & _ & HRA & _)).
      eapply (pre_k 16 0 m st d LB LBL ra ra sp tp fc lo B _ st5 d5 m6 LBL5 fc5);
        [lia| unfold GzCloseS.GZCLOSE_STACK_S; lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP| exact INV5| exact XB5|
         exact DS5| exact DC5| exact DA5| exact STKc5| exact HRA]. }
    pose proof CPC as CPC'. destruct CPC' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d5))))
                (gz_fd g)) as [[rM eM] sM] eqn:SCM.
    assert (SC5 : SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (DslZlibS.zt_errno (DState.d_t d5)) (gz_fd g) = (r, e', sy'))
      by (rewrite DT5; exact SC).
    destruct (sys_close_e _ _ _ _ _ _ _ _ _ _ SCM SC5) as (ER & ES & EX). subst rM sM.
    eapply evt_mono.
    { eapply (close_evt HCLOSE); [rewrite SPM; exact SYSP| rewrite SPM; exact ERRP| reflexivity| lia| exact SCM]. }
     
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & (SC7 & EC7)).
    subst ms7. cbn [ITree.epost fst snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' []) d5) in *.
    assert (DB6 : DState.d_blocks d6 = DState.d_blocks d5) by reflexivity.
    assert (DS6 : DState.d_sched32 d6 = DState.d_sched32 d) by exact DS5.
    assert (DA6 : DState.d_alloc_n d6 = DState.d_alloc_n d) by exact DA5.
    assert (DC6 : DState.d_cfg d6 = DState.d_cfg d) by exact DC5.
    assert (D6S : DslZlibS.zt_sys (DState.d_t d6) = sy') by reflexivity.
    assert (D6E : DslZlibS.zt_errno (DState.d_t d6) = e') by reflexivity.
    assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d6)))]).
    { rewrite D6E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
      rewrite E2. exact EC7. }
    rewrite SPM in MU7, ST7.
    pose proof (tsys_cpost m6 m7 st5 d5 d6 LB LBL5 ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc5 lo B CPC MU7 WM7 MI7 ST7
                  ltac:(rewrite D6S; exact SC7) EC7' DB6 eq_refl eq_refl eq_refl) as CPclose.
    assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPclose USP); [| exact FR6]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia))]. }
    assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV5 XB5
                  (tls_ok _ _ _ _ _ HRH HTP XB5) DS5 DC5 DA5 CPclose STK7) as INV6.
    assert (XB6 : forall a, (((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                              \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a) \/ False)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|[]]. exact (XB5 a H). }
    pose proof CPclose as CPc'. destruct CPc' as ((_ & STKc6 & _) & _). rewrite USP in STKc6.
     
    assert (S_NP : ~ In (gz_self g) [gz_path_blk g]) by (intros [E|[]]; exact (SNEP (eq_sym E))).
    assert (BKS5 : bmapS (DState.d_blocks d6) LBL5 (gz_self g) = Some kS) by exact (BK5 _ kS S_NP (BK4 _ kS S_NM BKS3)).
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS4). intros b' [<-|[]] Lb'. rewrite BKp4 in Lb'. injection Lb' as E.
      apply S_NP. left. exact (HINJ _ _ kp kS PATH_IN SELF_IN Lkp LkS (f_equal blk_id E)). }
     
    to_evtU. zstep. zstep. zstep. apply evt_done.
    unfold gzr_k7. cbv beta.
    eapply zseq_cps with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL5) (lo := lo) (B := B) (b := gz_self g) (k := kS).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite DB6, LK5, (existsb_notin _ _ S_NP), LK4, (existsb_notin _ _ S_NM). exact LKS3.
          * exists kS. split; [exact BKS5| exact IkS5].
      - exact BKS5.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite SPM.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ st5 d6 m7 LBL5 fc5);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP| exact INV6| exact XB6|
           exact DS6| exact DC6| exact DA6| exact STKc6| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u7 d7] st7 ms8 (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                           & F7 & fc7 & m8 & LBL7 & E8 & CP7 & FP7 & _).
    subst ms8. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP7 as (DE7 & LK7 & LS7 & BK7).
    rewrite SPM in CP7.
    assert (FR8 : rw_cells psegsUS m8 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP7 USP); [| exact FR7]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a LkS BKS5) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite LkS in Lk. injection Lk as <-. destruct (BLW kS IkS). lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK8 : stk psegsUS m8 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m8 _ _ FR8) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV6 XB6
                  (tls_ok _ _ _ _ _ HRH HTP XB6) DS6 DC6 DA6 CP7 STK8) as INV7.
     
    assert (XF7 : forall a, ((((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                               \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a) \/ False)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d6) LBL5) [gz_self g] a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [[H|[]]|H]; [exact (XF5 a H)|]. apply (fp_single _ _ _ _ a LkS BKS5) in H. right. exact H. }
    pose proof (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV7 XF7) as INV7w.
    assert (LC7 : forall k, In k LBL -> In k LBL7 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d6 LBL LBL5 LBL7 [gz_self g] _ _ LS7 _ LC5).
      intros b k [<-|[]] Lb. rewrite BKS5 in Lb. injection Lb as <-. split; [exact SELF_IN| exact LkS]. }
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in FR8 by lia.
    

    to_evtU. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS Z ZHooksD.G0 (gzr_res g r) d7 st7 _ _)).
    apply evt_done.
     
    rewrite (res_word r (gz_err g) (sys_close_r _ _ _ _ _ _ SC) ltac:(lia)).
    unfold GzCloseS.gzclose_post_s. cbv beta iota.
    exists t0g, t1g, t2g, (Z_to_bv 64 (gzr_res g r)), a2g, a3g, a4g, a5g, a6g, a7g, t3g, t4g, t5g, t6g, F7, fc7, m8, LBL7.
    split; [reflexivity|]. split; [exact INV7w| exact LC7].
  Qed.

  Theorem gzclose_r_walkU :
    @GzCloseSU.gzclose_r_spec_sU_stmt rc psegsUS AddrUS.d_fabsent AddrUS.f_gzclose_r RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv.
  Proof using FIH GZ_BMAP_LOOKUP GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RAUXV_TSYS GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_DISJ GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RPRES_BLK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TLS_CLIENT GZ_TSYS_BELOW HCLOSE HDFR HDGE HDIE HFREE HGERR HIEND RHINV_BUFS TLSB0.
    unfold GzCloseSU.gzclose_r_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha0 [Hp Hal] MR PRE.
    pose proof (GzCloseLeafPfU.word_range a0 p Ha0) as PR. pose proof (GzCloseLeafPfU.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (CP & (HR & HRI & _) & HIN).
    destruct (gzrep_fieldsU _ _ _ _ _ _ HR)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & REST & BSELF & RG & AP & BF).
    rewrite MR in CMD. unfold GZ_READ in CMD.
    to_evtU.
     
    zstep. zstep. br_f Br.
     
    zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
     
    zstep. rewrite (sx32_small 7247 ltac:(lia)). zstep. zstep. zstep. br_f Bm.
     
    pose proof CP as CP'. destruct CP' as ((HRH & _ & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & _).
    assert (SB : p + 248 <= ATOP).
    { destruct BSELF as (k0 & Lk0 & Ak0 & Sk0).
      destruct HIN as (_ & HINB & _). destruct (HINB (gz_self g) (or_introl eq_refl)) as (k1 & Lk1 & Ik1).
      rewrite Lk0 in Lk1. injection Lk1 as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HRH (in_or_app _ _ _ (or_intror Ik1))) as (_ & _ & BL). lia. }
     
    assert (DST : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
    change (Z.of_nat 32) with 32 in ST32, FRJ.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST32, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned sp + -32) [] 32 junk [] [8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. zstep. zstep. zstep.
     
    zstep.
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32 in RG'.
    destruct RG' as (_ & _ & _ & (FD0 & FD1) & (SZ0 & SZ1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER0 & ER1) & _).
    destruct (Z.eqb_spec (gz_size g) 0) as [SZE | SZN].
    {  
      rewrite SZE, (sx32_small 0 ltac:(lia)). zstep.
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsz end;
        [| exfalso; unfold bv_eqb in Bsz; apply Z.eqb_neq in Bsz; apply Bsz; reflexivity].
      apply evt_done.
      destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
        as [[r e'] sy'] eqn:SC.
      unfold GzCloseS.gzclose_r_z.
      apply (zliftS_run_eq _ (fun hk => gzr_k3 g hk)).
      { exact (run_prog0 _ _ _ _ _ _ g r e' sy' SC SZE). }
      assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
      assert (SPM : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      pose proof CP as CPy. destruct CPy as ((_ & LREL & _) & (HTP & _)).
      pose proof HIN as (NDB & HINB & HINJ).
      assert (HINB' : forall b, In b (gz_blks g) -> exists k, bmapS (DState.d_blocks d) LBL b = Some k /\ In k LBL)
        by exact HINB.
      assert (BLW : forall k, In k LBL -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
      { intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Hk))) as (B0 & _ & B1).
        split; lia. }
      destruct BSELF as (kS & LkS & AkS & SkS).
      destruct (HINB' (gz_self g) (or_introl eq_refl)) as (kS' & LkS' & IkS). unfold GzCloseS.gzc_L in LkS.
      rewrite LkS in LkS'. injection LkS' as <-.
      pose proof REST as (PATHB & PATHC & MSGOK & BUFOK & SOK).
      destruct PATHB as (kp & Lkp & Akp & Skp). unfold GzCloseS.gzc_L in Lkp.
      assert (PATH_IN : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
      destruct (HINB' _ PATH_IN) as (kp' & Lkp' & Ikp). rewrite Lkp in Lkp'. injection Lkp' as <-.
      pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP MUN WM MI ST) as INV0.
      rewrite SPM in FR, ST32.
       
      assert (GBF : gz_bufs g = false) by (unfold gz_bufs; rewrite SZE; reflexivity).
      destruct (BF GBF) as (EIN0 & EOUT0).
      assert (NDL0 : NoDup ([gz_self g; gz_path_blk g] ++ msg_blks g ++ gz_strm_blks (gz_strm g))).
      { pose proof NDB as ND. unfold gz_blks in ND. rewrite EIN0, EOUT0 in ND. exact ND. }
      assert (SELF_NX0 : ~ In (gz_self g) ([gz_path_blk g] ++ msg_blks g ++ gz_strm_blks (gz_strm g)))
        by exact (nodup_cons_notin _ _ NDL0).
      assert (PATH_NX0 : ~ In (gz_path_blk g) (msg_blks g ++ gz_strm_blks (gz_strm g)))
        by exact (nodup_cons_notin _ _ (nodup_app_r [gz_self g] _ NDL0)).
      assert (SNEP : gz_self g <> gz_path_blk g) by (intros E; apply SELF_NX0; left; exact (eq_sym E)).
      assert (P_NM : ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply PATH_NX0. apply in_or_app; left.
        unfold msg_blks. destruct (gz_msg g); [destruct Hi|]. destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (S_NM : ~ In (gz_self g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply SELF_NX0. apply in_or_app; right.
        apply in_or_app; left. unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (MSGF3 : forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km
                 /\ In km LBL /\ bmapS (DState.d_blocks d) LBL bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
      { intros bm sm EM. assert (OWN : In bm (gz_owned g)) by exact (in_owned_msg g bm sm EM).
        assert (BM_IN : In bm (gz_blks g)) by (unfold gz_owned in OWN; destruct (gz_blks g); [destruct OWN| right; exact OWN]).
        destruct (HINB' bm BM_IN) as (km & Lkm & Ikm). exists km.
        split; [exact Lkm|]. split; [exact Ikm|]. split; [exact Lkm|]. split; [exact OWN| exact BM_IN]. }
      assert (MSG4 : msg_ok psegsUS m1 (bmapS (DState.d_blocks d) LBL) g ma).
      { pose proof MSGOK as M0. unfold msg_ok in M0 |- *. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [exact M0|].
        destruct M0 as (HE & (km0 & Lkm0 & Akm & Skm) & CM). unfold GzCloseS.gzc_L in Lkm0.
        destruct (MSGF3 bm sm eq_refl) as (km & Lkm & Ikm & _ & _ & _).
        rewrite Lkm in Lkm0. injection Lkm0 as <-. destruct (BLW km Ikm) as (BM0 & BM1).
        split; [exact HE|]. split; [exists km; split; [exact Lkm| split; [exact Akm| exact Skm]]|].
        apply (keep_blk st LB LBL sp tp (fun _ => False) lo m st d m1 LBL fc B ma _ INV0 HRH HTP) in CM;
          [exact CM| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm| lia]| tauto]]. }
      assert (MFL : GzCloseCalleeS.ids_listed bmapS d LBL (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
        destruct (gz_msg g) as [|bm sm] eqn:EMSG; [split; [constructor| intros b []]|].
        destruct (gz_err g =? Z_MEM_ERROR); [split; [constructor| intros b []]|].
        split; [constructor; [intros Hn; inversion Hn| constructor]|].
        intros b [<-|[]]. destruct (MSGF3 bm sm eq_refl) as (km & Lkm & Ikm & _ & _ & _).
        split; [exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkm)| exists km; split; [exact Lkm| exact Ikm]]. }
      refine (gzr_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 st d LBL (fun _ => False) kS kp pa ma r e' sy'
                eq_refl Hp Hal ltac:(lia) ltac:(lia) CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV0
                (fun a H => False_ind _ H) (fun a H => False_ind _ H) (fun k Hk => or_introl Hk)
                eq_refl eq_refl eq_refl eq_refl FR ST32 CFD CPA C120 C128 MSG4 MFL MSGF3 Lkp Ikp
                (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkp) LkS IkS (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS) P_NM S_NM SNEP). }
    assert (SXV : exists v, sx32 (Z_to_bv 64 (gz_size g)) = Z_to_bv 64 v /\ 0 < v < 2^64).
    { destruct (Z_lt_dec (gz_size g) (2^31)).
      - exists (gz_size g). split; [apply sx32_small; lia| lia].
      - exists (gz_size g - 2^32 + 2^64). split; [| lia].
        rewrite sx32_big by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
        change (2 ^ Z.of_N 64) with (2^64). rewrite <- (Z.mod_add (gz_size g - 2^32) 1 (2^64)) by lia. f_equal; lia. }
    destruct SXV as (v & SXE & SXR). rewrite SXE.
    zstep.
    match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsz end.
    { exfalso. unfold bv_eqb in Bsz. apply Z.eqb_eq in Bsz. rewrite !unsigned_lit in Bsz by lia. lia. }
     
    zstep. zstep. zstep. zstep.
    apply evt_done.
     
    destruct (RHINV_BUFS _ _ _ _ (HRI MR) SZN) as ((bi & si & EIN) & (bo & so & EOUT) & (z & s & EST & ISC)).
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
      as [[r e'] sy'] eqn:SC.
     
    unfold GzCloseS.gzclose_r_z.
    apply (zliftS_run_eq _ (gzr_prog g z s bo bi)).
    { exact (run_prog_eq _ _ _ _ _ _ g r e' sy' SC z s bi si bo so SZN EST ISC EIN EOUT). }
    unfold gzr_prog.
    eapply zseq_cps with
      (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]).
    { exact (run_end _ _ _ _ _ [] z s ISC). }
    { intros l. exact (run_k1 _ _ _ _ _ l g r e' sy' SC bo bi). }
     
    assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    pose proof CP as CPx. destruct CPx as (_ & (_ & SP16 & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (SPM : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
    pose proof (@ATOP_hi rc) as HA1.
    pose proof CP as CPy. destruct CPy as ((_ & LREL & _) & _).
    pose proof HIN as (NDB & HINB & HINJ).
    assert (BLW : forall k, In k LBL -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
    { intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Hk))) as (B0 & _ & B1).
      split; lia. }
    assert (INF_IN : forall b, In b (gz_inf_blks s) -> In b (gz_blks g)).
    { intros b Hb. unfold gz_blks. rewrite EST. cbn [gz_strm_blks].
      apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hb. }
    pose proof REST as (PATHB & PATHC & MSGOK & BUFOK & SOK).
    unfold gz_strm_ok in SOK. rewrite EST in SOK.
    assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
      replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact SP16. }
    eapply implM_mono.
    { eapply HIEND with (LB := LB) (LBL := LBL) (lo := lo) (B := B).
      - rewrite unsigned_lit by lia. reflexivity.
      - apply (FIH m m1 _ _ (p + 136) z s SOK (fun b _ => eq_refl) WM).
        intros a [Hza | (b & k & Hb & Lk & Hza)]; apply (munch1w m m1 (bv_unsigned sp - 32) (bv_unsigned sp) _ MUN).
        + unfold gz_zs_kept in Hza. rewrite wa_unsigned by lia. left. lia.
        + destruct (HINB b (INF_IN b Hb)) as (k' & Lk' & Ik'). rewrite Lk in Lk'.
          injection Lk' as <-. destruct (BLW k Ik') as (B0 & B1).
          rewrite wa_unsigned by lia. left. lia.
      - exact ISC.
      - unfold GzCloseCalleeS.ids_listed. split.
        + pose proof NDB as ND. unfold gz_blks in ND. rewrite EST in ND. cbn [gz_strm_blks] in ND.
          do 4 apply nodup_app_r in ND. exact ND.
        + intros b Hb. destruct (HINB b (INF_IN b Hb)) as (k & Lk & Ik).
          split; [exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lk)| exists k; split; [exact Lk| exact Ik]].
      - pose proof BSELF as (k0 & Lk0 & Ak0 & Sk0).
        destruct (HINB (gz_self g) (or_introl eq_refl)) as (k0' & Lk0' & Ik0). unfold GzCloseS.gzc_L in Lk0, Lk0'.
        rewrite Lk0 in Lk0'. injection Lk0' as <-.
        exists k0. split; [exact Ik0|]. split; [lia|]. split; [lia|].
        intros b' Hb' Lb'.
        assert (E' : b' = gz_self g)
          by exact (HINJ b' (gz_self g) k0 k0 (INF_IN b' Hb') (or_introl eq_refl) Lb' Lk0 eq_refl).
        subst b'. pose proof NDB as ND. unfold gz_blks in ND. rewrite EST in ND. cbn [gz_strm_blks] in ND.
        apply (nodup_cons_notin _ _ ND). apply in_cons. repeat (apply in_or_app; right). exact Hb'.
      - rewrite SPM.
        eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S 32 IEND_STACK_SU 0 m m1);
          [lia| exact (proj1 HDIE)| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP|
           exact (fun x H => munch1w m m1 _ _ x MUN H)| exact (magree1 _ _ _ _ MUN WM)| exact WM| exact MI|
           rewrite <- SPM; exact ST32| exact S16| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u d1] st1 ms1 (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                           & F1 & fc1 & m2 & LBL1 & E1 & CP1 & FP1 & _).
    subst ms1. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP1 as (DE1 & LK1 & LS1 & BK1).
    assert (DT1 : DState.d_t d1 = DState.d_t d) by (rewrite DE1; reflexivity).
    assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d) by (rewrite DE1; reflexivity).
    assert (DS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite DE1; reflexivity).
    assert (DC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite DE1; reflexivity).
     
    assert (HINB' : forall b, In b (gz_blks g) -> exists k, bmapS (DState.d_blocks d) LBL b = Some k /\ In k LBL)
      by exact HINB.
    destruct BSELF as (kS & LkS & AkS & SkS).
    destruct (HINB' (gz_self g) (or_introl eq_refl)) as (kS' & LkS' & IkS). unfold GzCloseS.gzc_L in LkS.
    rewrite LkS in LkS'. injection LkS' as <-.
    assert (SELFIN : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS| lia]. }
    assert (INF_OWNED : forall b, In b (gz_inf_blks s) -> In b (gz_owned g)).
    { intros b Hb. apply in_owned_strm. rewrite EST. exact Hb. }
    pose proof CP as CPz. destruct CPz as (_ & (HTP & _)).
    pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP MUN WM MI ST) as INV0.
    pose proof INV0 as INV0'. destruct INV0' as ((_ & _ & _ & RH1 & _) & _).
    rewrite SPM in CP1.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; reflexivity).
    rewrite SPM in FR.
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP); [| exact FR]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros [(b & k & Hb & Lk & Hk) | Hk].
        + destruct (HINB' b (INF_IN b Hb)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
          destruct (BLW k Ik'). lia.
        + lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV0 (fun a H => False_ind _ H)
                  (fun i _ H => H) eq_refl eq_refl eq_refl CP1 STK2) as INV1.
     
    kb_keep CP1 RH1 HTP CFD CFD2 m2 SELFIN AP INF_OWNED.
    kb_keep CP1 RH1 HTP CPA CPA2 m2 SELFIN AP INF_OWNED.
    kb_keep CP1 RH1 HTP CIA CIA2 m2 SELFIN AP INF_OWNED.
    kb_keep CP1 RH1 HTP COA COA2 m2 SELFIN AP INF_OWNED.
    kb_keep CP1 RH1 HTP C120 C1202 m2 SELFIN AP INF_OWNED.
    kb_keep CP1 RH1 HTP C128 C1282 m2 SELFIN AP INF_OWNED.
     
    assert (GB : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZN).
    destruct (BUFOK GB) as (BIN & BOUT). rewrite EOUT in BOUT. rewrite EIN in BIN.
    destruct BOUT as ((ko & Lko & Ako & Sko) & _). destruct BIN as ((ki & Lki & Aki & Ski) & _).
    assert (NDL : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ [bo] ++ msg_blks g ++ gz_inf_blks s)).
    { pose proof NDB as ND. unfold gz_blks in ND. rewrite EIN, EOUT, EST in ND. cbn [gz_strm_blks] in ND. exact ND. }
    assert (BO_NI : ~ In bo (gz_inf_blks s)).
    { pose proof NDL as ND. do 2 apply nodup_app_r in ND.
      intros Hi. apply (nodup_app_disj [bo] _ bo ND (or_introl eq_refl)). apply in_or_app. right. exact Hi. }
    assert (BO_IN : In bo (gz_blks g)).
    { unfold gz_blks. rewrite EOUT. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. left. reflexivity. }
    destruct (HINB' bo BO_IN) as (ko' & Lko' & Iko). unfold GzCloseS.gzc_L in Lko. rewrite Lko in Lko'. injection Lko' as <-.
    destruct (BLW ko Iko) as (BO0 & BO1).
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzr_k1. cbv beta.
    eapply zseq_cps with
      (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT1.
      exact (run_k2 _ _ _ _ _ l g r e' sy' SC bi). }
     
    assert (XB1 : forall a, (False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a
                                       \/ p + 136 + 56 <= a < p + 136 + 64)) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [[] | [(b & k & Hb & Lk & Hk) | Hk]].
      - destruct (HINB' b (INF_IN b Hb)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
        exists k. split; [apply in_or_app; right; exact Ik'| lia].
      - apply SELFIN. lia. }
    pose proof CP1 as CP1'. destruct CP1' as ((_ & STKc1 & _) & _). rewrite USP in STKc1.
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (b := bo) (k := ko).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK1, (existsb_notin _ _ BO_NI). exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lko).
          * exists ko. split; [exact (BK1 bo ko BO_NI Lko)|].
            apply (LS1 ko Iko). intros b' Hb' Lb'. apply BO_NI.
            assert (E' : b' = bo) by exact (HINJ b' bo ko ko (INF_IN b' Hb') BO_IN Lb' Lko eq_refl).
            subst b'. exact Hb'.
      - exact (BK1 bo ko BO_NI Lko).
      - rewrite unsigned_lit by lia. symmetry. exact Ako.
      - rewrite SPM.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ st1 d1 m2 LBL1 fc1);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP| exact INV1| exact XB1| exact DS1| exact DC1| exact DA1|
           exact STKc1| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u2 d2] st2 ms2 (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                           & F2 & fc2 & m3 & LBL2 & E2 & CP2 & FP2 & _).
    subst ms2. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP2 as (DE2 & LK2 & LS2 & BK2).
    assert (DT2 : DState.d_t d2 = DState.d_t d) by (rewrite DE2; exact DT1).
    assert (DA2 : DState.d_alloc_n d2 = DState.d_alloc_n d) by (rewrite DE2; exact DA1).
    assert (DS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite DE2; exact DS1).
    assert (DC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite DE2; exact DC1).
    assert (BKo : bmapS (DState.d_blocks d1) LBL1 bo = Some ko) by exact (BK1 bo ko BO_NI Lko).
    assert (OWNo : forall x, In x [bo] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_out g bo so EOUT)).
    rewrite SPM in CP2.
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP); [| exact FR2]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a Lko BKo) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lko in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK3 : stk psegsUS m3 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV1 XB1
                  (tls_ok _ _ _ _ _ HRH HTP XB1) DS1 DC1 DA1 CP2 STK3) as INV2.
    pose proof CP1 as CP1''. destruct CP1'' as ((_ & _ & _ & RH2 & _) & _).
     
    assert (SELF_NX : ~ In (gz_self g) ([gz_path_blk g] ++ [bi] ++ [bo] ++ msg_blks g ++ gz_inf_blks s))
      by exact (nodup_cons_notin _ _ NDL).
    assert (SELF_IN : In (gz_self g) (gz_blks g)) by (left; reflexivity).
    assert (IkS1 : In kS LBL1).
    { apply (LS1 kS IkS). intros b' Hb' Lb'. apply SELF_NX.
      assert (E' : b' = gz_self g) by exact (HINJ b' (gz_self g) kS kS (INF_IN b' Hb') SELF_IN Lb' LkS eq_refl).
      subst b'. repeat (apply in_or_app; right). exact Hb'. }
    assert (SELFIN1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS1| lia]. }
    kb_keep1 CP2 RH2 HTP CFD2 CFD3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP CPA2 CPA3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP CIA2 CIA3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP C1202 C1203 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP C1282 C1283 m3 SELFIN1 AP Lko BKo OWNo.
     
    assert (BI_NX : ~ In bi ([bo] ++ msg_blks g ++ gz_inf_blks s)).
    { pose proof NDL as ND. apply nodup_app_r in ND. exact (nodup_app_disj [bi] _ bi ND (or_introl eq_refl)). }
    assert (BI_NI : ~ In bi (gz_inf_blks s)) by (intros Hi; apply BI_NX; apply in_or_app; right; apply in_or_app; right; exact Hi).
    assert (BI_NIo : ~ In bi [bo]) by (intros Hi; apply BI_NX; apply in_or_app; left; exact Hi).
    assert (BI_IN : In bi (gz_blks g)).
    { unfold gz_blks. rewrite EIN. apply in_or_app; right. apply in_or_app; left. left. reflexivity. }
    destruct (HINB' bi BI_IN) as (ki' & Lki' & Iki). unfold GzCloseS.gzc_L in Lki. rewrite Lki in Lki'. injection Lki' as <-.
    destruct (BLW ki Iki) as (BI0 & BI1).
    assert (BKi1 : bmapS (DState.d_blocks d1) LBL1 bi = Some ki) by exact (BK1 bi ki BI_NI Lki).
    assert (BKi2 : bmapS (DState.d_blocks d2) LBL2 bi = Some ki) by exact (BK2 bi ki BI_NIo BKi1).
    assert (Iki1 : In ki LBL1).
    { apply (LS1 ki Iki). intros b' Hb' Lb'. apply BI_NI.
      assert (E' : b' = bi) by exact (HINJ b' bi ki ki (INF_IN b' Hb') BI_IN Lb' Lki eq_refl). subst b'. exact Hb'. }
    assert (Iki2 : In ki LBL2).
    { apply (LS2 ki Iki1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as Eki.
      apply BI_NIo. left. exact (HINJ bo bi ko ki BO_IN BI_IN Lko Lki (f_equal blk_id Eki)). }
     
    assert (XB2 : forall a, ((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a
                                        \/ p + 136 + 56 <= a < p + 136 + 64))
                             \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB1 a H)|]. apply (fp_single _ _ _ _ a Lko BKo) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lko in Lk. injection Lk as <-.
      exists ko. split; [apply in_or_app; right; exact Iko| lia]. }
    pose proof CP2 as CP2'. destruct CP2' as ((_ & STKc2 & _) & _). rewrite USP in STKc2.
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzr_k2. cbv beta.
    eapply zseq_cps with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT2.
      exact (run_k3 _ _ _ _ _ l g r e' sy' SC). }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL2) (lo := lo) (B := B) (b := bi) (k := ki).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK2, (existsb_notin _ _ BI_NIo), LK1, (existsb_notin _ _ BI_NI).
            exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lki).
          * exists ki. split; [exact BKi2| exact Iki2].
      - exact BKi2.
      - rewrite unsigned_lit by lia. symmetry. exact Aki.
      - rewrite SPM.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ st2 d2 m3 LBL2 fc2);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| unfold GzCloseM.GZCLOSE_TICKS_S; lia| exact CP| exact INV2| exact XB2| exact DS2| exact DC2| exact DA2|
           exact STKc2| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u3 d3] st3 ms3 (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c
                           & F3 & fc3 & m4 & LBL3 & E3 & CP3 & FP3 & _).
    subst ms3. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP3 as (DE3 & LK3 & LS3 & BK3).
    assert (DT3 : DState.d_t d3 = DState.d_t d) by (rewrite DE3; exact DT2).
    assert (DA3 : DState.d_alloc_n d3 = DState.d_alloc_n d) by (rewrite DE3; exact DA2).
    assert (DS3 : DState.d_sched32 d3 = DState.d_sched32 d) by (rewrite DE3; exact DS2).
    assert (DC3 : DState.d_cfg d3 = DState.d_cfg d) by (rewrite DE3; exact DC2).
    assert (OWNi : forall x, In x [bi] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_in g bi si EIN)).
    assert (Lki1 : bmapS (DState.d_blocks d) LBL bi = Some ki) by exact Lki.
    rewrite SPM in CP3.
    assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP3 USP); [| exact FR3]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a Lki1 BKi2) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lki1 in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK4 : stk psegsUS m4 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV2 XB2
                  (tls_ok _ _ _ _ _ HRH HTP XB2) DS2 DC2 DA2 CP3 STK4) as INV3.
    pose proof CP2 as CP2''. destruct CP2'' as ((_ & _ & _ & RH3 & _) & _).
    assert (IkS2 : In kS LBL2).
    { apply (LS2 kS IkS1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as Eko.
      apply SELF_NX. assert (E' : bo = gz_self g) by exact (HINJ bo (gz_self g) ko kS BO_IN SELF_IN Lko LkS (f_equal blk_id Eko)).
      rewrite <- E'. apply in_or_app; right. apply in_or_app; right. left. reflexivity. }
    assert (SELFIN2 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL2) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS2| lia]. }
    kb_keep1 CP3 RH3 HTP CFD3 CFD4 m4 SELFIN2 AP Lki1 BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP CPA3 CPA4 m4 SELFIN2 AP Lki1 BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP C1203 C1204 m4 SELFIN2 AP Lki1 BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP C1283 C1284 m4 SELFIN2 AP Lki1 BKi2 OWNi.
    assert (XB3 : forall a, (((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a
                                         \/ p + 136 + 56 <= a < p + 136 + 64))
                              \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bi] a) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB2 a H)|]. apply (fp_single _ _ _ _ a Lki1 BKi2) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lki1 in Lk. injection Lk as <-.
      exists ki. split; [apply in_or_app; right; exact Iki| lia]. }
    pose proof CP3 as CP3'. destruct CP3' as ((_ & STKc3 & _) & _). rewrite USP in STKc3.
     
    assert (Iko1 : In ko LBL1).
    { apply (LS1 ko Iko). intros b' Hb' Lb'. apply BO_NI.
      assert (E' : b' = bo) by exact (HINJ b' bo ko ko (INF_IN b' Hb') BO_IN Lb' Lko eq_refl). subst b'. exact Hb'. }
    assert (MSGF : forall bm sm, gz_msg g = GzMsg bm sm -> exists km,
               bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL /\ In km LBL1 /\ In km LBL2 /\ In km LBL3
               /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ ZHooksD.blk_lookup bm (DState.d_blocks d3) <> None
               /\ ~ In bm (gz_inf_blks s) /\ ~ In bm [bo] /\ ~ In bm [bi] /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
    { intros bm sm EMSG.
      assert (NDL' : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ [bo] ++ [bm] ++ gz_inf_blks s))
        by (pose proof NDL as ND; unfold msg_blks in ND; rewrite EMSG in ND; exact ND).
      assert (BM_IN : In bm (gz_blks g)).
      { unfold gz_blks. rewrite EIN, EOUT, EMSG. do 3 (apply in_or_app; right). apply in_or_app; left. left. reflexivity. }
      assert (BM_NI : ~ In bm (gz_inf_blks s)).
      { pose proof NDL' as ND. do 3 apply nodup_app_r in ND. exact (nodup_app_disj [bm] _ bm ND (or_introl eq_refl)). }
      assert (BO_NM : ~ In bm [bo]).
      { pose proof NDL' as ND. do 2 apply nodup_app_r in ND. intros [E|[]].
        apply (nodup_app_disj [bo] _ bo ND (or_introl eq_refl)). apply in_or_app; left. left. exact (eq_sym E). }
      assert (BI_NM : ~ In bm [bi]).
      { pose proof NDL' as ND. apply nodup_app_r in ND. intros [E|[]].
        apply (nodup_app_disj [bi] _ bi ND (or_introl eq_refl)). apply in_or_app; right. apply in_or_app; left. left.
        exact (eq_sym E). }
      destruct (HINB' bm BM_IN) as (km & Lkm & Ikm).
      exists km. split; [exact Lkm|]. split; [exact Ikm|].
      assert (Ikm1 : In km LBL1).
      { apply (LS1 km Ikm). intros b' Hb' Lb'. apply BM_NI.
        assert (E' : b' = bm) by exact (HINJ b' bm km km (INF_IN b' Hb') BM_IN Lb' Lkm eq_refl). subst b'. exact Hb'. }
      assert (Ikm2 : In km LBL2).
      { apply (LS2 km Ikm1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as E.
        apply BO_NM. left. exact (HINJ bo bm ko km BO_IN BM_IN Lko Lkm (f_equal blk_id E)). }
      assert (Ikm3 : In km LBL3).
      { apply (LS3 km Ikm2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as E.
        apply BI_NM. left. exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (f_equal blk_id E)). }
      split; [exact Ikm1|]. split; [exact Ikm2|]. split; [exact Ikm3|].
      split; [exact (BK3 bm km BI_NM (BK2 bm km BO_NM (BK1 bm km BM_NI Lkm)))|].
      split.
      { rewrite LK3, (existsb_notin _ _ BI_NM), LK2, (existsb_notin _ _ BO_NM), LK1, (existsb_notin _ _ BM_NI).
        exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkm). }
      split; [exact BM_NI|]. split; [exact BO_NM|]. split; [exact BI_NM|].
      split; [exact (in_owned_msg g bm sm EMSG)| exact BM_IN]. }
     
    assert (MSG4 : msg_ok psegsUS m4 (bmapS (DState.d_blocks d3) LBL3) g ma).
    { pose proof MSGOK as M0. unfold msg_ok in M0 |- *.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG; [exact M0|].
      destruct M0 as (HE & (km0 & Lkm0 & Akm & Skm) & CM). unfold GzCloseS.gzc_L in Lkm0.
      destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm1 & Ikm2 & Ikm3 & BKm3 & _ & BM_NI & BO_NM & BI_NM & OWNm & BM_IN).
      rewrite Lkm in Lkm0. injection Lkm0 as <-. destruct (BLW km Ikm) as (BM0 & BM1).
      split; [exact HE|]. split; [exists km; split; [exact BKm3| split; [exact Akm| exact Skm]]|].
      assert (DJ : forall st0 LBX m0 k', RHEAP st0 (LB ++ LBX) m0 -> In km LBX -> In k' LBX -> blk_id km <> blk_id k' ->
                     forall a, ma <= a < ma + Z.of_nat (length sm + 1) -> ~ (blk_addr k' <= a < blk_addr k' + blk_size k')).
      { intros st0 LBX m0 k' RH0 I1 I2 NE a Ha. apply (blk_disj st0 (LB ++ LBX) m0 km k' RH0);
          [apply in_or_app; right; exact I1| apply in_or_app; right; exact I2| exact NE| lia]. }
       
      apply (keep_blk st LB LBL sp tp (fun _ => False) lo m st d m1 LBL fc B ma _ INV0 HRH HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm| lia]| tauto]].
       
      apply (keep_blk st LB LBL _ tp _ lo m1 st1 d1 m2 LBL1 fc1 B ma _ CP1 RH1 HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm| lia]|];
           intros [(b' & k' & Hb' & Lk' & Hk') | Hk'];
           [ destruct (HINB' b' (INF_IN b' Hb')) as (k'' & Lk'' & Ik''); rewrite Lk' in Lk''; injection Lk'' as <-;
             refine (DJ st LBL m1 k' RH1 Ikm Ik'' _ a ltac:(lia) Hk'); intros E; apply BM_NI;
             assert (E' : bm = b') by exact (HINJ bm b' km k' BM_IN (INF_IN b' Hb') Lkm Lk' E); subst b'; exact Hb'
           | destruct (AP bm km OWNm Lkm); lia ]].
       
      apply (keep_blk st1 LB LBL1 _ tp _ lo m2 st2 d2 m3 LBL2 fc2 B ma _ CP2 RH2 HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm1| lia]|];
           intros Hx; apply (fp_single _ _ _ _ a Lko BKo) in Hx; destruct Hx as (b' & k' & [<-|[]] & Lk' & Hk');
           rewrite Lko in Lk'; injection Lk' as <-;
           refine (DJ st1 LBL1 m2 ko RH2 Ikm1 Iko1 _ a ltac:(lia) Hk'); intros E; apply BO_NM; left;
           exact (HINJ bo bm ko km BO_IN BM_IN Lko Lkm (eq_sym E))].
       
      apply (keep_blk st2 LB LBL2 _ tp _ lo m3 st3 d3 m4 LBL3 fc3 B ma _ CP3 RH3 HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm2| lia]|];
           intros Hx; apply (fp_single _ _ _ _ a Lki1 BKi2) in Hx; destruct Hx as (b' & k' & [<-|[]] & Lk' & Hk');
           rewrite Lki1 in Lk'; injection Lk' as <-;
           refine (DJ st2 LBL2 m3 ki RH3 Ikm2 Iki2 _ a ltac:(lia) Hk'); intros E; apply BI_NM; left;
           exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (eq_sym E))].
      exact CM. }
    assert (MFL : GzCloseCalleeS.ids_listed bmapS d3 LBL3 (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG.
      - split; [constructor| intros b []].
      - destruct (gz_err g =? Z_MEM_ERROR).
        + split; [constructor| intros b []].
        + destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm1 & Ikm2 & Ikm3 & BKm3 & LKm3 & _).
          split; [constructor; [intros Hn; inversion Hn| constructor]|].
          intros b [<-|[]]. split; [exact LKm3| exists km; split; [exact BKm3| exact Ikm3]]. }
     
    destruct PATHB as (kp & Lkp & Akp & Skp). unfold GzCloseS.gzc_L in Lkp.
    assert (PATH_IN : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
    destruct (HINB' _ PATH_IN) as (kp' & Lkp' & Ikp). rewrite Lkp in Lkp'. injection Lkp' as <-.
    assert (PATH_NX : ~ In (gz_path_blk g) ([bi] ++ [bo] ++ msg_blks g ++ gz_inf_blks s)).
    { pose proof (nodup_app_r [gz_self g] _ NDL) as ND. exact (nodup_cons_notin _ _ ND). }
    assert (P_NI : ~ In (gz_path_blk g) (gz_inf_blks s)) by (intros Hi; apply PATH_NX; do 3 (apply in_or_app; right); exact Hi).
    assert (P_NO : ~ In (gz_path_blk g) [bo]) by (intros Hi; apply PATH_NX; apply in_or_app; right; apply in_or_app; left; exact Hi).
    assert (P_NIi : ~ In (gz_path_blk g) [bi]) by (intros Hi; apply PATH_NX; apply in_or_app; left; exact Hi).
    assert (P_NM : ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply PATH_NX. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
    assert (BKp3 : bmapS (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp)
      by exact (BK3 _ kp P_NIi (BK2 _ kp P_NO (BK1 _ kp P_NI Lkp))).
    assert (Ikp1 : In kp LBL1).
    { apply (LS1 kp Ikp). intros b' Hb' Lb'. apply P_NI.
      assert (E' : b' = gz_path_blk g) by exact (HINJ b' _ kp kp (INF_IN b' Hb') PATH_IN Lb' Lkp eq_refl). subst b'. exact Hb'. }
    assert (Ikp2 : In kp LBL2).
    { apply (LS2 kp Ikp1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as E.
      apply P_NO. left. exact (HINJ bo _ ko kp BO_IN PATH_IN Lko Lkp (f_equal blk_id E)). }
    assert (Ikp3 : In kp LBL3).
    { apply (LS3 kp Ikp2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as E.
      apply P_NIi. left. exact (HINJ bi _ ki kp BI_IN PATH_IN Lki Lkp (f_equal blk_id E)). }
    assert (LKp3 : ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d3) <> None).
    { rewrite LK3, (existsb_notin _ _ P_NIi), LK2, (existsb_notin _ _ P_NO), LK1, (existsb_notin _ _ P_NI).
      exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkp). }
    assert (S_NP : ~ In (gz_self g) [gz_path_blk g]) by (intros Hi; apply SELF_NX; apply in_or_app; left; exact Hi).
    assert (S_NIi : ~ In (gz_self g) [bi])
      by (intros Hi; apply SELF_NX; apply in_or_app; right; apply in_or_app; left; exact Hi).
    assert (S_NO : ~ In (gz_self g) [bo])
      by (intros Hi; apply SELF_NX; do 2 (apply in_or_app; right); apply in_or_app; left; exact Hi).
    assert (S_NI : ~ In (gz_self g) (gz_inf_blks s)) by (intros Hi; apply SELF_NX; do 4 (apply in_or_app; right); exact Hi).
    assert (S_NM : ~ In (gz_self g) (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply SELF_NX. do 3 (apply in_or_app; right).
      apply in_or_app; left. unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
    assert (BKS3 : bmapS (DState.d_blocks d3) LBL3 (gz_self g) = Some kS)
      by exact (BK3 _ kS S_NIi (BK2 _ kS S_NO (BK1 _ kS S_NI LkS))).
    assert (IkS3 : In kS LBL3).
    { apply (LS3 kS IkS2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as Eki.
      apply SELF_NX. assert (E' : bi = gz_self g) by exact (HINJ bi (gz_self g) ki kS BI_IN SELF_IN Lki LkS (f_equal blk_id Eki)).
      rewrite <- E'. apply in_or_app; right. left. reflexivity. }
    assert (LKS3 : ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d3) <> None).
    { rewrite LK3, (existsb_notin _ _ S_NIi), LK2, (existsb_notin _ _ S_NO), LK1, (existsb_notin _ _ S_NI).
      exact (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS). }
    assert (SNEP : gz_self g <> gz_path_blk g) by (intros E; apply S_NP; left; exact (eq_sym E)).
    assert (MSGF3 : forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL
               /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
    { intros bm sm EM. destruct (MSGF bm sm EM) as (km & Lkm & Ikm & _ & _ & _ & BKm3 & _ & _ & _ & _ & OWNm & BM_IN).
      exists km. split; [exact Lkm|]. split; [exact Ikm|]. split; [exact BKm3|]. split; [exact OWNm| exact BM_IN]. }
     
    assert (XF3 : forall a, (((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a
                                         \/ p + 136 + 56 <= a < p + 136 + 64))
                              \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bi] a) ->
              GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [[[[]|[(b & k & Hb & Lk & Hk)|Hk]]|H]|H].
      - left. right. exists b, k. split; [exact (INF_IN b Hb)|].
        split; [intros E; apply S_NI; rewrite <- E; exact Hb|]. split; [exact Lk| exact Hk].
      - left. left. lia.
      - apply (fp_single _ _ _ _ a Lko BKo) in H. destruct H as (b & k & [<-|[]] & Lk & Hk).
        left. right. exists bo, k. split; [exact BO_IN|]. split; [intros E; apply S_NO; left; exact E|].
        split; [exact Lk| exact Hk].
      - apply (fp_single _ _ _ _ a Lki1 BKi2) in H. destruct H as (b & k & [<-|[]] & Lk & Hk).
        left. right. exists bi, k. split; [exact BI_IN|]. split; [intros E; apply S_NIi; left; exact E|].
        split; [exact Lk| exact Hk]. }
     
    assert (LC1 : forall k, In k LBL -> In k LBL1 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d LBL LBL LBL1 (gz_inf_blks s) _ _ LS1 _ (fun k Hk => or_introl Hk)).
      intros b k Hb Lb. split; [exact (INF_IN b Hb)| exact Lb]. }
    assert (LC2 : forall k, In k LBL -> In k LBL2 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d1 LBL LBL1 LBL2 [bo] _ _ LS2 _ LC1).
      intros b k [<-|[]] Lb. rewrite BKo in Lb. injection Lb as <-. split; [exact BO_IN| exact Lko]. }
    assert (LC3 : forall k, In k LBL -> In k LBL3 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d2 LBL LBL2 LBL3 [bi] _ _ LS3 _ LC2).
      intros b k [<-|[]] Lb. rewrite BKi2 in Lb. injection Lb as <-. split; [exact BI_IN| exact Lki1]. }
     
    to_evtU. zstep. apply evt_done.
    refine (gzr_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4 st3 d3 LBL3 _ kS kp pa ma r e' sy'
              eq_refl Hp Hal ltac:(lia) ltac:(lia) CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV3 XB3 XF3 LC3
              DT3 DA3 DS3 DC3 FR4 STKc3 CFD4 CPA4 C1204 C1284 MSG4 MFL MSGF3 BKp3 Ikp3 LKp3 BKS3 IkS3 LKS3 P_NM S_NM SNEP).
  Qed.
End GzCloseRWalk.
