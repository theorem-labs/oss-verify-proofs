(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflRHU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): THE R CASE's machine side at hp <> 0, as
   ZiInflProofU's RPost does at hp = 0. J6U's frame now also lists the header's writes (ICall6hp.hregs6: the struct
   and its present buffers). Each of them is one of the header's ranges (hregs_in), so             's H2 places it:
   a client range, off the image, below ab. The heap, the client frame (zi2X's header clause over the call's exit
   record hd', with J6U's frame narrowed to hd': F3,                    , a named premise until            lands it),
   the image side and the output's tail carry over as at hp = 0. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP U2Kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RDriver_iface.   (* P's relro bounds PRELRO_LO / HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* implM_getD' / _prefix' / _ret_then / _modify_ret' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import BridgeKit RegsFull.   (* evt_of_msteps_mkR, rfull_mkR *)
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6hp InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflHdXP ZiInflProofP ZiInflCarP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqH InflateIeqHW InflateIeq16 InflatePHead InflateInvApi InflateInvC InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require H_updwinP ZiInflWP ZiInflTwfhP ZiInflDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICallN6hp InflCtx6p Infl6Bp Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6Bhp ICall6Bp InflRod6p.   (*          the G case at hp <> 0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq16D InflateHpTie.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.

(** an interval off the image misses every image address / image range *)
Lemma outside_offimg : forall (W : list (Z * Z)) a,
  Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W -> AddrP.img_lo <= a < AddrP.img_hi -> outside W a.
Proof.
  intros W a FW Ha. induction FW as [|[lo hi] W' Hx FW' IH]; cbn [outside]; [exact I|].
  cbn [fst snd] in Hx. split; [lia| exact IH].
Qed.

Lemma disjoint_offimg : forall (W : list (Z * Z)) A n,
  Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W -> AddrP.img_lo <= A -> A + n <= AddrP.img_hi ->
  0 <= n -> disjoint_from W A n.
Proof.
  intros W A n FW H1 H2 H3. induction FW as [|[lo hi] W' Hx FW' IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst snd] in Hx. split; [lia| exact IH].
Qed.

Local Ltac inlk := cbn [In]; repeat (first [ left; reflexivity | right ]).

Lemma ibw_head : forall s h, ZiInflHmU.ibw (iset_head s h) = ZiInflHmU.ibw s. Proof. intros [] h; reflexivity. Qed.
Lemma ibw_len : forall s l, ZiInflHmU.ibw (iset_length s l) = ZiInflHmU.ibw s. Proof. intros [] l; reflexivity. Qed.
Lemma length_length : forall s l l', iset_length (iset_length s l) l' = iset_length s l'. Proof. intros [] l l'; reflexivity. Qed.

(** the leave's pre-state commutes with the head *)
Lemma lv_pre_whd : forall w h, InflateHmBridge.lv_pre (InflatePHead.whd w h)
  = (iset_head (fst (InflateHmBridge.lv_pre w)) h, snd (InflateHmBridge.lv_pre w)).
Proof.
  intros [s c r] h. destruct s. unfold InflateHmBridge.lv_pre, InflatePHead.whd, RESTORE. cbn [w_s w_c w_r]. cbv zeta.
  cbn. destruct (_ && _); reflexivity.
Qed.

(*               (G10 speed, ed.2: infl_D_core_h's Qed;      ENGINE-QED; proofs only): equations the kernel would otherwise
   find by conversion over the walk's big terms (              bisection: 0.8 s per `reflexivity` between two zr_strm of
   zret_of_icall at different return codes, 2.3 s for the infl_D_P_h argument whose type names the cursor record's
   projections and ZIface's zlength). Each is proved once over variables. *)
(* `cbn [fst snd] in H` changes H's printed type only: the kernel redoes that conversion at H's uses, comparing
   `snd (a, b)` with `snd (lv_pre (mkW ..))` by reducing lv_pre (1.0 s at EZ, 0.9 s at BR / ESN). These rewrites leave
   proof terms instead. *)
Lemma pair_fst_eq : forall (A B : Type) (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma pair_snd_eq : forall (A B : Type) (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
Lemma zr_strm_rc : forall c r1 r2, zr_strm (zret_of_icall c r1) = zr_strm (zret_of_icall c r2).
Proof. reflexivity. Qed.
Lemma zr_output_rc : forall c r1 r2, zr_output (zret_of_icall c r1) = zr_output (zret_of_icall c r2).
Proof. reflexivity. Qed.
Lemma zr_strm_zret : forall c r, zr_strm (zret_of_icall c r) = zstrm_of_icall c.
Proof. reflexivity. Qed.
Lemma izs_norm : forall pv S F M pv' S' a b oo oc (o : list Z) s z1 z2, pv' = pv -> S' = S ->
  izs_cells F M pv' a b (oo + ZIface.zlength o) (oc - ZIface.zlength o) s S' z1 z2 ->
  izs_cells F M pv a b (oo + zlength o) (oc - zlength o) s S z1 z2.
Proof. intros * -> -> H. exact H. Qed.
Lemma dt_norm : forall pv M pv' v, pv' = pv -> MemRel.cell DPImg.psegs M (pv' + 88) 4 v -> MemRel.cell DPImg.psegs M (pv + 88) 4 v.
Proof. intros * -> H. exact H. Qed.

(** F1 at hp <> 0, the NAME / COMMENT length tie: a hooked call's NAME / COMMENT exit has its header loop's length
    (pc-inflate's InflateHpTie.hm_exit_len), which M1's hlenq ties to J6U's header loop's *)
Lemma hltie_hp : forall flush ist sT zc hd hp {St} (hooks : zhooks St) (g g' : St) x,
  InflateIeqHW.IDISP_HL ivar_16 flush -> InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 -> hp <> 0 ->
  Inflate.inflateStateCheck ist = false -> InflateHead.inflate_hm ivar_16 hooks ist zc flush hd g = Prog.MRet (x, g') ->
  InflateIeq.hlen_live (is_mode (fst (fst x))) = true ->
  is_length (fst (fst x)) = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
    (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall zc))) hp, hd))))).
Proof.
  intros flush ist sT zc hd hp St hooks g g' x IDH CARi ZC N4 SQ HL H0 HP0 Hc E HM.
  destruct (InflateHpTie.hm_exit_len ivar_16 hooks ist zc flush hd g x g' Hc E HM) as (stop & w & EL0 & EL & EM).
  rewrite InflateHmBridge.went_W1M in EL0.
  (* zlib 1.4 (                 ): hloop_model_j6u relates the exit records at SOME total_in tq (the lead's 1.4
     statement); the length clause does not look at it *)
  destruct (InflateIeqHW.hloop_model_j6u flush ist sT zc hd hp IDH CARi ZC N4 SQ HL H0 HP0)
    as (_ & _ & (tq & HW & _)).
  destruct HW as (_ & (_ & _ & (_ & HLQ & _))).
  rewrite EL0 in HLQ. cbn [fst snd] in HLQ.
  assert (ETS : forall w0 t0, w_s (InflateInvC.wpad (InflatePad.tin_set w0 t0)) = w_s (InflateInvC.wpad w0))
    by (intros [? ? ?] ?; reflexivity).
  rewrite ?(ETS w tq) in HLQ.
  rewrite EL. symmetry. apply HLQ. change (InflateIeqH.hlenM (is_mode (w_s w)) = true). rewrite <- EM. exact HM.
Qed.

Section ZiInflRH.
  Context {rc : runConstT}.

  (** the free stack across a denying hook entered at sp - 272: its rpres keeps [sp - 272, sp), wmono the rest (a
      lemma of its own so its lia calls see a small context) *)
  Lemma stk_after_hook : forall (m0 m1 m3 m4 : mem) LBc lo spv,
    stk psegs m0 lo spv -> AddrP.img_hi <= lo -> lo <= spv - 272 -> wmono psegs m0 m1 ->
    rpres LBc (spv - 272) hook_X m1 m3 -> stk psegs m3 lo (spv - 272) -> wmono psegs m3 m4 -> stk psegs m4 lo spv.
  Proof.
    intros m0 m1 m3 m4 LBc lo spv ST HI L1 WM1 RP3 ST3 WM4.
    assert (ST1 : stk psegs m1 lo spv) by (apply U2Kit.stk_wmono with (M := m0); [exact ST| lia| exact WM1]).
    pose proof ST1 as (L0 & L2 & STW1).
    assert (ST3h : stk psegs m3 (spv - 272) spv).
    { split; [lia|]. split; [lia|]. intros a Ha.
      destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      destruct (RP3 a ltac:(lia) ltac:(left; lia) NXa) as (E3 & W3).
      split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
    apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
    exact (stk_merge psegs m3 lo (spv - 272) spv ST3 ST3h ltac:(lia)).
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
    Variable hp : Z.

    (** the statement's implM goal at hp (inflate_stmtP's conclusion; ZiInflProofP.infl_goal at hp) *)
    Definition infl_goal_h : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).

    (** ZiInflProofP.infl_R_shape at hp: the model run keeps the ghost, the machine runs to ra, the post at every exit
        register file *)
    Lemma infl_R_shape_h : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegs)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ srep_inf m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
              /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
           (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
      infl_goal_h.
    Proof.
      intros x R' m' RUN MS' POST. unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      eapply (evt_of_msteps_mkR psegs _ _ FR _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact MS'|].
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      destruct x as [[ist' zr] hd']. exact (POST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER).
    Qed.

  Section RPostH.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte) (hb : InflHdSp.hbufs).
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis HP0 : hp <> 0.
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W hp.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].
    (* the header (inflate_stmtP's hrep at hp,             's H2) and the buffer pointers J6U's hrep6 files *)
    Hypothesis HR : ZtHrepP.hrep m HA (is_head ist) hd.
    Hypothesis HAH : HA (is_head ist) = Some hp.
    Hypothesis PX : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdSp.hb_x hb).
    Hypothesis PN : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 2) (GzHeader.gzh_name hd) (InflHdSp.hb_n hb).
    Hypothesis PC : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdSp.hb_c hb).
    Hypothesis HH2 : forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
      rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
      /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab.

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

  Section Narrow.
    (* the call's exit record (J6U's hd'):                     F3 narrows J6U's header frame to it (          ); a
       named premise of the case until F3 lands *)
    Variable hdx : GzHeader.gz_header.
    Hypothesis HREL : ZiHdKept.hrel hd hdx.
    Hypothesis HSH : ZiHdKept.hshort hdx.

    #[local] Abbreviation LH := (U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdx)).

    (** J6U's write list at hp = 0, as the post reads it *)
    Definition wl0 (nout : Z) : list (Z * Z) :=
      [(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
      ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))]).

    (** each header write of the narrowed frame is one of the header's ranges, at the entry record and the exit one
        (a buffer the exit record still has kept its length: hrel with hshort) *)
    Lemma hregs_in : forall iv, In iv LH ->
      exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ In r (ZtRepP.head_ranges HA (is_head ist, hdx))
                /\ iv = (fst r, fst r + snd r) /\ 0 <= snd r.
    Proof.
      intros iv Hiv. unfold U2Kit.fm_ivs, ICall6hp.hregs6 in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ((w & n) & <- & Hin). cbn [fst snd].
      pose proof HR as (_ & (s & HS & GC) & OX & ON & OCm). rewrite HAH in HS. injection HS as <-.
      destruct GC as (S0 & S8 & S256 & _).
      pose proof (ZiHdKept.hrel_short hd hdx HREL HSH) as (KX & KN & KC & _).
      destruct Hin as [E|Hin].
      { injection E as <- <-. exists (hp, Z.of_N GzHeader.SIZEOF_gz_header).
        split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. rewrite unsigned_lit by lia. split; [reflexivity| lia]. }
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| apply in_app_or in Hin; destruct Hin as [Hin|Hin]].
      - revert Hin. destruct (GzHeader.gzh_extra hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KX. try rewrite El' in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in OX. rewrite El in OX. destruct OX as (p & Hp & _ & P0 & PB & _).
        rewrite PX' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El', PX', EL; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. rewrite unsigned_lit by lia. unfold ZIface.zlength. rewrite EL. split; [reflexivity| lia].
      - revert Hin. destruct (GzHeader.gzh_name hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KN. try rewrite El' in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in ON. rewrite El in ON. destruct ON as (p & Hp & _ & P0 & PB & _).
        rewrite PN' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepP.obuf_range. rewrite El', PN', EL. left. reflexivity.
      - revert Hin. destruct (GzHeader.gzh_comment hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KC. try rewrite El' in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in OCm. rewrite El in OCm. destruct OCm as (p & Hp & _ & P0 & PB & _).
        rewrite PC' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepP.obuf_range. rewrite El', PC', EL. left. reflexivity.
    Qed.

    (** a client range of the caller is a write the heap allows (ZiInflProofP.rcr_write_ok at the range's end) *)
    Lemma rcr_write_ok_h : forall LB' A n, rclient_range LB' (bv_unsigned sp) A n -> 0 <= n -> ATOP <= bv_unsigned sp ->
      rclient_write_ok LB' (A, A + n).
    Proof.
      intros LB' A n [H|[H|(b & Hb & H1 & H2)]] Hn AT; unfold rclient_write_ok; cbn [fst snd].
      - left. lia.
      - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
      - right; right. exists b. split; [exact Hb| lia].
    Qed.

    (** the facts of each header write the post reads: an allowed heap write, inside the exit record's hfp, off the
        image, below ab *)
    Lemma hregs_facts : forall iv, In iv LH ->
      rclient_write_ok (LB ++ LBL) iv /\ (forall a, fst iv <= a < snd iv -> ZtHrepP.hfp HA (is_head ist) hdx a)
      /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) /\ snd iv <= ab /\ fst iv <= snd iv.
    Proof.
      intros iv Hiv. destruct (hregs_in iv Hiv) as (r & Hr & Hr' & -> & R0). cbn [fst snd].
      destruct (HH2 r Hr) as (RC & _ & RO & RAB). open_pre. unfold ZI_STACK_P in LOSP.
      split.
      { apply rcr_write_ok_h; [| exact R0| lia].
        destruct RC as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
        right; right. exists b. split; [apply in_or_app; left; exact Hb| lia]. }
      split; [intros a Ha; exists r; split; [exact Hr'| lia]|].
      split; [lia|]. split; [lia| lia].
    Qed.

    (** J6U's frame_mod at hp <> 0 as the post's write list: wl0, then the header's writes *)
    Lemma infl_fm_Rh : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch (wl0 nout ++ LH) m m' /\ wmono psegs m m' /\ StoreOk.mem_grows m m'.
    Proof.
      intros m' nout FM P0 P1 O0 N0 O1. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM) as [MU WM]. destruct FM as [_ MG].
      split; [| split; [exact WM| exact MG]].
      revert MU. unfold U2Kit.fm_ivs at 1. rewrite map_app. fold (U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdx)).
      unfold wl0, FlGen6p.wz, FlGen6p.iblocks. cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w].
      destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [map fst snd app].
      - rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU.
      - destruct (IWP W0) as (_ & ALW & (WP0 & WI) & W47). rewrite ALW in W47, WI |- *.
        pose proof (Z.pow_nonneg 2 (is_wbits sT) ltac:(lia)) as P2.
        rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU.
    Qed.

    (** the heap at the exit: wl0's writes as at hp = 0, the header's by H2 *)
    Lemma infl_heap_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' -> 0 <= nout <= out_cap ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      RHEAP st (LB ++ LBL) m'.
    Proof.
      intros m' nout MU WM PVR NO OUTR. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
      - constructor; [left; cbn [fst]; lia|].
        constructor; [apply (rcr_write_ok_h (LB ++ LBL) pv 112); [| lia| lia]|].
        { destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; unfold ZSTRM_SIZE' in H|].
          - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
          - right; right. exists b. split; [apply in_or_app; left; exact Hb| unfold ZSTRM_SIZE' in H2; lia]. }
        constructor; [apply (rcr_write_ok_h (LB ++ LBL) outp nout); [| lia| lia]|].
        { destruct OUTR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left|].
          - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
          - right; right. exists b. split; [exact Hb| lia]. }
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd];
                      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - apply Forall_forall. intros iv Hiv. exact (proj1 (hregs_facts iv Hiv)).
    Qed.

    (** the client frame: wl0's writes as at hp = 0; the header's inside zi2X's header clause (the INPUT record's hfp) *)
    Lemma infl_rpres_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m'.
    Proof.
      intros m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
      - constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; left; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; right; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        constructor; [| constructor].
        left; cbn [fst snd]; intros a Ha; right; left. exists bw, blkW.
        split; [unfold inf_blks; rewrite <- EWB; cbn; tauto|]. split; [exact LBW| unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - apply Forall_forall. intros iv Hiv. left. intros a Ha.
        right; right; right; left. split; [exact HP0| exact (proj1 (proj2 (hregs_facts iv Hiv)) a Ha)].
    Qed.

    (** the image side at the exit: every write off the image (the header's by H2), so the     / errno cells, the aux
        vector, the pristine segments and the stack carry over *)
    Lemma infl_image_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
    Proof.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      (* every write is off the image, and below ab *)
      assert (FO : Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) (wl0 nout ++ LH)).
      { apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). constructor; [cbn [fst snd]; lia| constructor].
        - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts iv Hiv)))). }
      assert (DJ : forall A n, AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> 0 <= n -> disjoint_from (wl0 nout ++ LH) A n)
        by (intros A n H1 H2 H3; exact (disjoint_offimg _ A n FO H1 H2 H3)).
      assert (OFF : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside (wl0 nout ++ LH) a)
        by (intros a Ha; exact (outside_offimg _ a FO Ha)).
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| apply DJ; lia]. }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]|].
      { pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBS))))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          (*               (G10 speed): each interval's lia over the frame / block facts (5.5 s u at zr12); fallback kept *)
          repeat (apply Forall_cons; [cbn [fst snd];
            first [solve [clear - RS1 RS2 RS4 ES ENS S0 SI LOSP ATL AL AA SPAB AB PVAB OAB OP0 OUI PV0 PVI NO; lia] | lia]|]).
          apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW). destruct (IWP W0) as (_ & _ & (WP0 & WI) & _).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBW))))
            as (RW1 & RW2 & RW3 & RW4 & RW5).
          unfold RAUXV_CELL, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          constructor; [cbn [fst snd]; first [solve [clear - RW1 RW2 RW4 EW ENW WP0 WI LOSP AL AA SPAB AB; lia] | lia]| constructor].
        - apply Forall_forall. intros iv Hiv. destruct (hregs_facts iv Hiv) as (_ & _ & HO & HB & _).
          unfold RAUXV_CELL. split; [exact HB| lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI| exact MU|]; intros a Ha; apply OFF; lia|].
      apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM].
    Qed.

    Lemma outside_app2 : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
    Proof. intros W1 W2 x H1 H2. induction W1 as [|[a b] W1 IH]; cbn in *; [exact H2| tauto]. Qed.
    Lemma outside_all : forall (WL : list (Z * Z)) x, (forall iv, In iv WL -> ~ (fst iv <= x < snd iv)) -> outside WL x.
    Proof.
      intros WL x H. induction WL as [|[a b] WL IH]; cbn [outside]; [exact I|].
      split; [exact (H (a, b) (or_introl eq_refl))| apply IH; intros iv Hiv; exact (H iv (or_intror Hiv))].
    Qed.

    (** ZiInflProofP.infl_regs_R *)
    Lemma infl_regs_Rh : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 x28 x29 x30 x31 : word) (rcv : Z),
      let R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
      let R' := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                    x29 x30 x31 in
      getr R' 1 = ra -> getr R' 2 = sp -> getr R' 10 = Z_to_bv 64 rcv ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R' r = getr R0 r) ->
      x1 = ra /\ x2 = sp /\ x3 = gp /\ x4 = tp /\ x8 = s0 /\ x9 = s1 /\ x10 = Z_to_bv 64 rcv
      /\ x18 = s2 /\ x19 = s3 /\ x20 = s4 /\ x21 = s5 /\ x22 = s6 /\ x23 = s7 /\ x24 = s8 /\ x25 = s9 /\ x26 = s10 /\ x27 = s11.
    Proof.
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             rcv R0 R' E1 E2 E10 EK.
      split; [exact E1|]. split; [exact E2|].
      split; [exact (EK 3%bv ltac:(cbn; tauto))|]. split; [exact (EK 4%bv ltac:(cbn; tauto))|].
      split; [exact (EK 8%bv ltac:(cbn; tauto))|]. split; [exact (EK 9%bv ltac:(cbn; tauto))|]. split; [exact E10|].
      split; [exact (EK 18%bv ltac:(cbn; tauto))|]. split; [exact (EK 19%bv ltac:(cbn; tauto))|].
      split; [exact (EK 20%bv ltac:(cbn; tauto))|]. split; [exact (EK 21%bv ltac:(cbn; tauto))|].
      split; [exact (EK 22%bv ltac:(cbn; tauto))|]. split; [exact (EK 23%bv ltac:(cbn; tauto))|].
      split; [exact (EK 24%bv ltac:(cbn; tauto))|]. split; [exact (EK 25%bv ltac:(cbn; tauto))|].
      split; [exact (EK 26%bv ltac:(cbn; tauto))| exact (EK 27%bv ltac:(cbn; tauto))].
    Qed.

    (** zi_hook_post's frame half at hp, over the exit record (ZiInflProofP.infl_post_R_frame) *)
    Lemma infl_post_R_frame_h : forall (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' WL rcv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' P MU WM MI' ST' RV HP' AEF' ERR' AUX' RP PP.
      open_pre.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RV|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; exact HP'|]. split; [reflexivity|].
      split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split; [exact RP|].
      exact PP.
    Qed.

    (** the R post's P half at hp: the exit twin sJ at the head witness hp (dp_srep_exit_h), the header (its hrep at the
        exit record given) *)
    Lemma infl_post_R_Ph : forall (m' : mem) (sJ ist' : inflate_state) (zr : ZRet),
      StoreOk.mem_grows m m' -> wmono psegs m m' ->
      FL_IREP m' (IP pv S W) (iset_head sJ hp) -> is_head sJ = is_head sT ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) ->
      -4 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= out_cap -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      ZtHrepP.hrep m' HA (is_head ist) hdx ->
      (fun (m' : mem) (L' : N -> option block) (nb : list (N * (bptr * Z))) (fr : list N) =>
          fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
          /\ srep_inf m' L' HA pv (zr_strm zr) ist'
          /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
          /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                 CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
          /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
          /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros m' sJ ist' zr MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB HRP. cbv beta.
      destruct (ZiInflHdXP.dp_srep_exit_h _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W hp inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, hp; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros _; exact HRP| exact FB].
    Qed.

    (** THE R POST at hp: J6U's exit (ICall6hp.inflate_fl_Rh with the frame narrowed to the exit record, F3), the header's
        hrep6 at the exit record, the model's facts, the placement premises (the output apart from the header: OHF) *)
    Lemma infl_post_Rh : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                 x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 1 = ra ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 2 = sp ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 10 = Z_to_bv 64 (zr_rc zr) ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
         getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                   x29 x30 x31) r
         = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r) ->
      nout = zlength (zr_output zr) ->
      FL_IREP m' (IP pv S W) (iset_head sJ hp) -> is_head sJ = is_head sT ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + nout) (out_cap - nout)
                (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      ExSmallIface.holds DPImg.psegs m' outp (zr_output zr) ->
      MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      InflHdSp.hrep6 m' hp hb hdx ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a) ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ srep_inf m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
           /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             m' nout sJ ist' zr NO FM E1 E2 E10 EK EN IR EHJ IZ HO DT RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL ESB EWB MSG Q1 Q2 Q3 Q4 RCV CR
             FB H6 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF.
      destruct (infl_regs_Rh x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31 (zr_rc zr) E1 E2 E10 EK)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      pose proof OPL as (OP0 & OUI).
      pose proof PRE as (HP & _ & _ & _ & AUX & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      destruct (infl_fm_Rh m' nout FM PV0 ltac:(unfold ZSTRM_SIZE' in PVAB; lia) OP0 ltac:(lia) ltac:(lia)) as (MU & WM & MG).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IVT).
      destruct IVT as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      (* the output's untouched tail: off every write, the header's included *)
      assert (OT : forall x, outp + zlength (zr_output zr) <= x < outp + out_cap -> outside (wl0 nout ++ LH) x).
      { intros x Hx. apply outside_app2.
        - destruct (ODJ x ltac:(lia)) as [NS NB].
          assert (XS : ~ (S <= x < S + 7176)).
          { intros HS. apply NB. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
            split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia]. }
          assert (XP : ~ (pv <= x < pv + 112)).
          { intros HX. apply NS. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
          assert (XK : bv_unsigned sp <= x \/ x < bv_unsigned sp - 416).
          { (*               (G10 speed): each case's lia over its own facts (12.2 + 1.9 s u at zr12 over the whole context);
               the original lia stays as the fallback *)
            destruct OUTR as [H|[H|(b & Hb & H1 & H2)]];
              [left; first [solve [clear - H Hx NO HO CR; lia] | lia]
              | right; first [solve [clear - H Hx NO HO CR LOSP AL ATL AA; lia] | lia]|].
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5).
            right; first [solve [clear - B1 B2 B4 H1 H2 Hx NO HO CR LOSP AL ATL AA; lia] | lia]. }
          unfold wl0. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW).
          assert (XW : ~ (W <= x < W + arr_len (is_window sT))).
          { intros HW. apply NB. exists bw, blkW.
            (*               (G10 speed): tauto and lia over their own facts (10.3 + 3.1 s u at zr12); originals as fallbacks *)
            split; [unfold inf_blks; rewrite <- EWB; cbn; first [solve [clear - EBW; tauto] | tauto]|].
            split; [exact LBW| unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; first [solve [clear - HW EW ENW; lia] | lia]]. }
          repeat split; first [solve [match goal with HN : nout = zlength _ |- _ => clear - XS XP XK XW Hx NO HN; lia end] | lia].
        - apply outside_all. intros iv Hiv Hx'. destruct (hregs_in iv Hiv) as (r & Hr & _ & -> & _). cbn [fst snd] in Hx'.
          apply (OHF x ltac:(lia)). exists r. split; [exact Hr| lia]. }
      subst nout.
      destruct (infl_image_Rh m' (zlength (zr_output zr)) MU WM NO PVI PV0 OPL PVAB OAB) as (AEF' & ERR' & AUX' & MI' & ST').
      apply (infl_post_R_frame_h m' (wl0 (zlength (zr_output zr)) ++ LH) (zr_rc zr));
        [exact MU| exact WM| exact MI'| exact ST'| exact RCV| | exact AEF'| exact ERR'
             | exact AUX'| |].
      - exact (infl_heap_Rh m' (zlength (zr_output zr)) MU WM PVR NO OUTR).
      - exact (infl_rpres_Rh m' (zlength (zr_output zr)) MU WM NO ESB EWB).
      - apply (infl_post_R_Ph m' sJ ist' zr MG WM IR EHJ IZ DT MSG Q1 Q2 Q3 Q4 RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL); [| exact CR| lia| exact FB|].
        + exact (ZiInflProofP.infl_out_cells m outp out_cap junk OUT m' _ (zr_output zr) MU WM OT HO ltac:(lia)).
        + exact (ZiInflHdXP.dp_hrep_of6 m m' HA (is_head ist) hp hd hdx hb HR HAH WM PX PN PC H6 HREL).
    Qed.
  End Narrow.

    (** J6U's header loop exit record at hp (ICall6h's hd') *)
    Definition hdoutR : GzHeader.gz_header :=
      snd (snd (InflateHead.inf_loop_h ivar_16 flush
                  (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                     hp, hd))).

    (** J6U's run of the head-erased twin at hp, its frame narrowed to the exit record (ICall6hp.inflate_fl_Rh after F3) *)
    Definition infl_JRhN (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      let r := snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)) in
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z) (sh : inflate_state),
        InflateHmBridge.brel (sh, r) (fst (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)), r)
        /\ 0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
             (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdoutR)
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
        /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
        /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
        /\ FlGen6p.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6p.FL_KEEP
        /\ (nout = zlength (zr_output r) /\ -4 <= zr_consumed r <= zlength inb
            /\ FL_IREP m' (FlGen6p.IP pv S W) (iset_head sh hp)
            /\ izs_cells FL_MSGA m' pv (inp + zr_consumed r) (zlength inb - zr_consumed r) (outp + nout) (out_cap - nout)
                 (zr_strm r) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook
            /\ ExSmallIface.holds DPImg.psegs m' outp (zr_output r)
            /\ (W = 0 <-> is_window_blk sh = None)
            /\ MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm r)))
        /\ InflHdSp.hrep6 m' hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR
        (* F2: the machine's exit length is the header run's *)
        /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
             (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                hp, hd))))).

    Lemma hshort_of_hrep6 : forall (M : mem) H hb' g, InflHdSp.hrep6 M H hb' g -> ZiHdKept.hshort g.
    Proof.
      intros M H hb' g R6.
      destruct R6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & BX & BN & BC).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold InflHdSp.obuf6 in BX, BN, BC.
      split; [| split]; [destruct (GzHeader.gzh_extra g) | destruct (GzHeader.gzh_name g) | destruct (GzHeader.gzh_comment g)];
        try exact I; unfold ZIface.zlength in *; lia.
    Qed.

    (** a twin at a changed length, where the first state's length is dead (F1: live_length, or NAME / COMMENT) *)
    Lemma SEQ_set_length_r : forall u1 u2 l, InflateIeq.SEQ u1 u2 ->
      (InflateIeq.live_length u2 = true \/ InflateIeq.hlen_live (is_mode u2) = true -> l = is_length u2) ->
      InflateIeq.SEQ u1 (iset_length u2 l).
    Proof.
      intros u1 u2 l (C & K & L & R) HL. split; [exact C|]. split; [exact K|]. split; [| exact R].
      intros X. assert (X2 : InflateIeq.live_length u2 = true \/ InflateIeq.hlen_live (is_mode u2) = true).
      { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in C.
        replace (is_mode u2) with (is_mode u1) by congruence. replace (is_flags u2) with (is_flags u1) by congruence. exact X. }
      change (is_length (iset_length u2 l)) with l. rewrite (HL X2). exact (L X).
    Qed.

    (** SEQ through the bridge onto a twin at a chosen length: the length clause is the caller's (F1 at hp <> 0, where
        the hooked run's NAME / COMMENT length is not the plain run's) *)
    Lemma SEQ_relen : forall x p c l, InflateHmBridge.brel x p -> InflateIeq.SEQ (fst p) c ->
      (InflateIeq.live_length (fst x) = true \/ InflateIeq.hlen_live (is_mode (fst x)) = true -> l = is_length (fst x)) ->
      InflateIeq.SEQ (fst x) (iset_length c l).
    Proof.
      intros [hs hz] [ps pz] c l (B1 & _ & _ & _) SQp HL. cbn [fst] in B1, SQp, HL |- *.
      assert (Eh : hs = iset_length ps (is_length hs)).
      { rewrite <- (ZiInflHmU.iset_length_eta0 hs) at 1.
        change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
        rewrite B1. reflexivity. }
      revert HL. rewrite Eh. intros HL.
      unfold InflateIeq.SEQ, InflateIeq.SEQX in SQp |- *. destruct SQp as (H1 & H2 & H3 & Hr).
      split; [exact H1|]. split; [exact H2|]. split; [| exact Hr].
      intros X. exact (HL X).
    Qed.

    (** THE R CASE at hp <> 0: J6U's narrowed run of the head-erased twin (F3's form), the model's facts, and F1 as named
        premises (the length clause at the entry, hlenq, and through one dispatch step, IDISP_HL) *)
    Lemma infl_R_core_h : forall (ans : option (Prog.blk * (Z -> Z))),
      InflateIeqHW.IDISP_HL ivar_16 flush -> InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      snd (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush) = None ->
      infl_JRhN ans ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a) ->
      infl_goal_h.
    Proof.
      intros ans IDH CARi HLq HI0 ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
        unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INB; lia. }
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      (* sT's run, and the head-erased twin's (the head erased from it) *)
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
      pose proof (InflatePHead.inflate_p_head ivar_16 ans sT (mkZCall inb out_cap z) flush 0) as EHP.
      pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans sT (mkZCall inb out_cap z) flush CART ZC N4') as CARJ.
      pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans sT (mkZCall inb out_cap z) flush) as IBJ.
      pose proof (InflateIeq16.inflate_p_keephead ivar_16 ans sT (mkZCall inb out_cap z) flush) as KHJ.
      destruct (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) as [[sTs zT] aT] eqn:EPT.
      cbn [fst snd] in EASK, ZEQ, SQR, EDT, EHP, CARJ, IBJ, KHJ.
      unfold infl_JRhN in JR. cbv zeta in JR.
      rewrite EHP in ASK, JR. cbn [fst snd] in ASK, JR. subst aT. specialize (IBJ eq_refl).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ0 EWBJ0 EWLJ0.
      (* the model's run asks nothing either, and its header record is J6U's (M1) *)
      assert (ASKi : snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = None) by (rewrite <- EASK; reflexivity).
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmU.hm_noask_brel req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans G ASKi) as (x & RUN & BR & _).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct Ui as ((SR & _) & _). destruct SR as (Mr & _). change (is_mode (iset_head ist 0)) with (is_mode ist) in Mr.
        unfold Inflate.inflateStateCheck. unfold HEAD, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; lia. }
      assert (HD : snd x = hdoutR).
      { rewrite (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ x Hc RUN).
        rewrite InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      destruct JR as (regs' & m' & nout & sh & BRJ & NO & FM & MS & E10 & E2 & E1 & EK & (EN & CRJ & IR & IZ & HO & WIFF & DT)
                      & H6 & HRL & HLF).
      eapply (infl_R_shape_h x regs' m' RUN).
      { replace (ret_pc ra) with (Z_to_bv 64 (bv_unsigned ra)); [exact MS|].
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAE & _).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        rewrite ERP. apply Z_to_bv_bv_unsigned. }
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
             x31 ER. subst regs'.
      destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HD |- *. subst hd'.
      pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
      assert (EZ : zT = zr) by (rewrite (ZiInflHmU.zret_eq _ zT ZEQ EDT); exact (eq_sym BR4)).
      (* F1 at hp <> 0: a NAME / COMMENT exit's length is J6U's header loop's (hltie_hp, M1), so the machine's (F2) *)
      assert (HLT : InflateIeq.hlen_live (is_mode ist') = true -> is_length sh = is_length ist').
      { intros HM. rewrite HLF. symmetry.
        exact (hltie_hp flush ist sT (mkZCall inb out_cap z) hd hp _ _ _ _ IDH CARi ZC N4' SQ HLq HI0 HP0 Hc
                 RUN HM). }
      cbv zeta in MR. rewrite <- BR4 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
      rewrite EZ in BRJ, E10, EN, CRJ, IZ, HO, DT.
      (* the post's twin: the machine's exit state with the model's head *)
      destruct BRJ as (B1 & B2 & B3 & _). cbn [fst snd] in B1, B2, B3.
      assert (Eh : sh = iset_length (iset_head sTs 0) (is_length sh)).
      { rewrite <- (ZiInflHmU.iset_length_eta0 sh) at 1.
        change (iset_length sh (is_length sh)) with (iset_length (iset_length sh 0) (is_length sh)). rewrite B1. reflexivity. }
      assert (EHI : is_head sTs = is_head ist) by (rewrite KHJ; exact EHD).
      set (sJ := iset_head sh (is_head ist)).
      assert (EsJ : sJ = iset_length sTs (is_length sh)).
      { unfold sJ. rewrite Eh at 1. rewrite <- EHI. destruct sTs; reflexivity. }
      assert (SQJ' : InflateIeq.SEQ ist' sJ).
      { rewrite EsJ. apply (SEQ_relen (ist', zr) _ sTs (is_length sh) BR SQR). cbn [fst].
        destruct (InflateIeq.hlen_live (is_mode ist')) eqn:HH; [intros _; exact (HLT eq_refl)|].
        intros [XL|XH]; [| discriminate XH].
        (* off NAME / COMMENT: the live length, the plain run's, the twin's and the machine's *)
        pose proof BR as (B1' & B2' & _). cbn [fst] in B1', B2'.
        set (P := fst (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush))) in *.
        assert (XP : InflateIeq.live_length P = true).
        { change (InflateIeq.live_length (iset_length P 0) = true). rewrite <- B1'. exact XL. }
        pose proof SQR as (CS & _ & SL & _).
        assert (XT : InflateIeq.live_length sTs = true).
        { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in CS.
          replace (is_mode sTs) with (is_mode P) by congruence. replace (is_flags sTs) with (is_flags P) by congruence.
          exact XP. }
        transitivity (is_length sTs); [exact (B2 XT)|]. rewrite (B2' XP). exact (SL (or_introl XP)). }
      assert (CARsh : InflateCarDef.CAR sh) by exact (InflateCarInflate.car_brel sh (iset_head sTs 0) CARJ B1 B2 B3).
      assert (CARsJ : InflateCarDef.CAR sJ) by exact CARsh.
      assert (ESBJ : is_self_blk sJ = is_self_blk sT) by (rewrite EsJ; exact ESBJ0).
      assert (EWBJ : is_window_blk sJ = is_window_blk sT) by (rewrite EsJ; exact EWBJ0).
      assert (EWLJ : arr_len (is_window sJ) = arr_len (is_window sT)) by (rewrite EsJ; exact EWLJ0).
      assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
      pose proof SQJ' as SQJ0. rewrite EsJ in SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQJ0.
      destruct SQJ0 as (ECJ & _). change (InflateIeq.icoreq sTs = InflateIeq.icoreq ist') in ECJ.
      unfold InflateIeq.icoreq in ECJ. injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
      assert (EBL : inf_blks ist' = inf_blks ist).
      { unfold inf_blks. rewrite <- ESBq, <- EWBq, ESBJ0, EWBJ0, ESB0, EWB0. reflexivity. }
      assert (E1' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 1 = ra) by (rewrite Z_to_bv_bv_unsigned in E1; exact E1).
      assert (E2' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 2 = sp) by (rewrite Z_to_bv_bv_unsigned in E2; exact E2).
      assert (CRZ : -4 <= zr_consumed zr <= zlength inb) by lia.
      (* zlib 1.4: J6U's kept registers are the same fourteen, listed in the 1.4 frame's order (FlGen6u.FL_KEEP) *)
      assert (EK' : forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
                getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31) r
                = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r).
      { (*               (G10 speed,     ; proof only): the fourteen listed registers are FL_KEEP's in another order: one
           case per register, each closed by walking FL_KEEP (left; reflexivity | right); was tauto over 14 x 14 register
           disjuncts (49.4 s u at zr12) *)
        intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *.
        repeat (destruct Hr as [<-|Hr]; [repeat (first [left; reflexivity | right]) |]).
        destruct Hr. }
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's: the twin is the plain run's state on sT
         up to its length (EsJ), which keeps the pair (ZiKeepRq); the hooked row keeps the model's (ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - rewrite EsJ, ZiKeepRq.rqp_set_length.
          pose proof (ZiKeepRq.inflate_p_rqp ivar_16 ans sT (mkZCall inb out_cap z) flush) as K. rewrite EPT in K. exact K.
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      exact (infl_post_Rh hdoutR HRL (hshort_of_hrep6 m' hp hb hdoutR H6) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m' nout sJ ist' zr NO FM E1' E2' E10 EK' EN IR EHJ
               IZ HO DT (ZiInflCarP.isk_ranges_of_car sJ CARsJ) (ZiInflCarP.isk_inv_of_car sJ sT S W CARsJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ' RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB H6 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF).
    Qed.

    (* ---- the D case at hp <> 0: the hook's side ---- *)

    (** the hook's pre at the W run's exit, the W frame narrowed to the exit record (ZiInflWP.infl_W_hookpre) *)
    Lemma infl_W_hookpre_h : forall (hdx : GzHeader.gz_header), ZiHdKept.hrel hd hdx -> ZiHdKept.hshort hdx ->
      forall (m1 : mem) (nout : Z), 0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> outp + out_cap <= ab ->
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdx)) m m1 /\ wmono psegs m m1 /\ StoreOk.mem_grows m m1
      /\ hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) tp fc lo ab.
    Proof.
      intros hdx HREL HSH m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB.
      pose proof OPL as (OP0 & OUI).
      open_pre. unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      destruct (infl_fm_Rh hdx m1 nout FM PV0 ltac:(unfold ZSTRM_SIZE' in PVAB; lia) OP0 ltac:(lia) ltac:(lia)) as (MU & WM & MG).
      destruct (infl_image_Rh hdx HREL HSH m1 nout MU WM NO PVI PV0 OPL PVAB OAB) as (AEF' & ERR' & AUX' & MI' & ST').
      rewrite ZiInflWP.sd_alloc_n_self in AEF'.
      split; [exact MU|]. split; [exact WM|]. split; [exact MG|].
      unfold hook_preR. rewrite !unsigned_lit by (unfold H_updwinP.P_UW_RA_ZA; lia).
      split; [exact (infl_heap_Rh hdx HREL HSH m1 nout MU WM PVR NO OUTR)|].
      split; [exact AEF'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact MI'|].
      split; [exact (proj1 (stk_split psegs m1 lo (bv_unsigned sp - 272) (bv_unsigned sp) ST' ltac:(unfold HOOK_STACK_P in *; lia)))|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [unfold H_updwinP.P_UW_RA_ZA; reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [unfold ZI2_TICKS in AN1; lia| exact CFG].
    Qed.

    (** the header's footprint at a later record (hrel, short buffers) lies in the entry record's ranges *)
    Lemma hfp6_ranges : forall (g' : GzHeader.gz_header) zz, ZiHdKept.hrel hd g' -> ZiHdKept.hshort g' ->
      InflHdSp.hfp6 hp hb g' zz -> exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros g' zz HREL HSH Hz.
      pose proof (ZiHdKept.hrel_short hd g' HREL HSH) as (KX & KN & KC & _).
      unfold InflHdSp.hfp6, InflHdSp.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz KX. destruct (GzHeader.gzh_extra g') as [l'|]; intros Hz KX; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. rewrite EL in Hz. lia.
      - revert Hz KN. destruct (GzHeader.gzh_name g') as [l'|]; intros Hz KN; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz KC. destruct (GzHeader.gzh_comment g') as [l'|]; intros Hz KC; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    #[local] Abbreviation wR0 := (ZiInflWP.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** J6U's call state with the header at the hook's return memory (ZiInflWP.infl_W_twf3 over TWFH): the hook keeps
        every client cell outside hook_X, the header's included *)
    Lemma infl_W_twf3_h : forall (regs' : bvmap 5 word) (sz : Z) (m1 m3 : mem),
      ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1 hp hb hd ->
      rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> stk psegs m3 lo (bv_unsigned sp - 272) ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m3 hp hb hd.
    Proof.
      intros regs' sz m1 m3 TW RP ST3 PVI PVR OPL OUTR INI INR.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _).
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR.
      assert (NX : forall a, (a < AddrP.img_lo \/ AddrP.img_hi <= a) -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (REF : forall b, In b (LB ++ LBL) -> In b (LB ++ LBL)) by (intros b Hb; exact Hb).
      (* the header at the W run's exit record: kept buffers, short *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cxx & rxx & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf & HKf).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf) as HSf.
      apply (ZiInflTwfhP.twfh_local wR0 regs' _ inp outp (iset_head sT 0) _ flush _ _ sz m1 m3 hp hb hd); [| | | exact TW].
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        cbn [FlGen6p.ip_p FlGen6p.ip_strm zc_avail_out zc_input].
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        rewrite <- (Z_to_bv_bv_unsigned a). change (Z_to_bv 64 (bv_unsigned a)) with (wa (bv_unsigned a)).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) (bv_unsigned a)).
        { destruct Ha as [H|[H|[H|[H|H]]]].
          - left. unfold FL_ZWD in H. lia.
          - right; right. exists blkS. split; [apply in_or_app; right; exact INS| unfold FL_ISTATE_N in H; lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact PVR| lia]| exact LIB| lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact OUTR| exact H]| exact REF| lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact INR| cbn [zc_input] in H; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact LIB| lia]. }
        assert (NXa : ~ hook_X (bv_unsigned a)).
        { apply NX. destruct Ha as [H|[H|[H|[H|H]]]]; unfold FL_ZWD, FL_ISTATE_N in H; cbn [zc_input zc_avail_out] in H; unfold ZIface.zlength, Prelim.zlength in *; lia. }
        exact (proj1 (RP (bv_unsigned a) Ra CL NXa)).
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        unfold FL_FRA, FL_ZWD in Ha.
        destruct ST3 as (_ & _ & STW). destruct (STW (bv_unsigned a) ltac:(lia)) as (WV & _).
        rewrite U2Kit.wview_above in WV by lia. unfold wa in WV. rewrite Z_to_bv_bv_unsigned in WV. exact WV.
      - intros zz Hzz Hfp. destruct (hfp6_ranges _ zz HKf HSf Hfp) as (r & Hr & Hzr).
        destruct (HH2 r Hr) as (RC & _ & RO & _).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) zz).
        { eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact RC| exact Hzr]| exact LIB| lia]. }
        assert (NXa : ~ hook_X zz) by (apply NX; lia).
        change (Z_to_bv 64 zz) with (wa zz). exact (proj1 (RP zz Hzz CL NXa)).
    Qed.

    (** the D post's P half at hp (ZiInflDP.infl_D_P): J6U's MEM exit state, the model's head put on it, as srep's twin
        at the head witness hp; no window *)
    Lemma infl_D_P_h : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) (iset_head sJ hp) ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds DPImg.psegs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks d) LBL) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      intros m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3 WM4 IR4 IZ4 DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI
             OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6p.ip_p FlGen6p.ip_strm FlGen6p.ip_w] in SCJ, WCJ, WLJ.
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrP.img_lo \/ AddrP.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - (*               (G10 speed): the off-image fact and y's range are all it needs (10.0 s u at zr12) *)
          unfold hook_X, PAEF_BLOCK. first [solve [clear - HO Hy; lia] | lia]. }
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWP.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| first [solve [clear - ES ENS; lia] | lia]]).
      assert (SO : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWP.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWP.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWP.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        unfold inf_blks. rewrite <- ESBq, <- EWBq, SBJ, WBJ, ESB0, EWB0. apply Permutation_refl. }
      split.
      { unfold srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, W, hp.
        unfold ZiRepP.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarP.isk_ranges_of_car _ CARJ)|].
        split; [unfold ZiRepP.isk_blocks_hz in *; rewrite SBJ, WBJ, LNJ; exact BLK|].
        split.
        { unfold ZiRepP.isk_wr, IS_SIZE, ISLayout.isl_SIZE.
          split; [exact (ZiInflWP.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros HW; exfalso; exact (HW W0)| exact (ZiInflWP.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepP.isk_apart. split; [exact APS|]. intros HW. exfalso. exact (HW W0). }
        exact (ZiInflCarP.isk_inv_of_car _ sT S W CARJ IVT WBJ LNJ). }
      split; [exact CUJ|].
      destruct (ZiInflWP.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** J6U's run of the head-erased twin to the zalloc call at hp, its frame narrowed to the exit record (F3) *)
    Definition infl_JWhN (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
             (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdoutR)
        /\ (W = 0
            /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                               (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrP.f_updatewindow + 0x4c))) m1 (seg_rom psegs))
            /\ getr regs' 13 = Z_to_bv 64 AddrP.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
            /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 272)
            /\ getr regs' 3 = gp /\ getr regs' 4 = tp
            /\ ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
                 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1 hp hb hd).

    (** the header's ranges stay writable through the W run, the hook and the denied run *)
    Lemma hdr_wr_chain : forall (m1 m3 m4 : mem), wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 ->
      wmono psegs m3 m4 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) -> wr_at psegs m4 (fst r) (snd r).
    Proof.
      intros m1 m3 m4 WM1 RP3 WM4 r Hr. destruct (HH2 r Hr) as (RC & WR & RO & _).
      pose proof WR as (W0 & W1 & _).
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      destruct (Z_lt_le_dec (snd r) 0) as [Neg|Nn].
      { split; [exact W0|]. split; [exact W1|]. intros i Hi. lia. }
      apply ZiInflWP.stk_wr; [| exact Nn].
      eapply ZiInflWP.stk_chain; [exact WR| exact RO| exact WM1| exact RP3| exact WM4|].
      intros y Hy. split.
      - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ RC Hy)| exact LIB| lia].
      - unfold hook_X, PAEF_BLOCK. lia.
    Qed.

    (** THE D CASE at hp <> 0 (ZiInflDP.infl_D_core over the header layer): the hooked run asks, the schedule denies *)
    Lemma infl_D_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      infl_JWhN sz -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      infl_goal_h.
    Proof.
      intros ans sz ZAD IDH CARi HLq HI0 ZC N4 ASK AEB JW URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB)
        as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      (* the model's header record is J6U's (M1) *)
      assert (HD1 : hd1 = hdoutR).
      { pose proof (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ _ Hc RUN) as E.
        cbn [snd] in E. rewrite E, InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      subst hd1.
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWP.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 272)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the W run's exit record: the header kept and short; the window's size *)
      assert (HRK1 : InflHdSp.hrep6 m1 hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR).
      { pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
        exact (conj HRf1 HKf1). }
      destruct HRK1 as (HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { clear - TW. destruct TW as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
      (* the hook denies: a0 = 0, the client cells kept, the tick *)
      eapply evt_cut.
      { exact (ZAD d st (LB ++ LBL) m1 (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp x5 x6 x7
                 x8 x9 x10 (Z_to_bv 64 AddrP.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                 x30 x31 FR fc lo ab items 1 errv HPRE ltac:(lia) ltac:(lia) ltac:(unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia) AEB). }
      intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                  & E3' & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 272)) = bv_unsigned sp - 272) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      set (RH := mkR (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6').
      pose proof (infl_W_twf3_h regs' items m1 m3 TW RP3' ST3' PVI PVR OPL OUTR INI INR) as TW3.
      assert (RK : FlGen6p.rkeep regs' RH FlGen6p.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6p.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinP.P_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6hp.inflate_fl_deniedh (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6p.IP pv S W) (iset_head sT 0)
                  (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp AddrP.f_fa_zalloc_hook
                  AddrP.f_fa_zfree_hook items hp hb hd TW3 RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia))
        as (regs4 & m4 & s0x4 & cx & rx & L0 & DEN).
      cbv zeta in DEN.
      destruct DEN as (EL2 & RL0 & EST & EL0 & LN2 & WB2 & MS4 & FM4 & E10 & E2' & E1' & RK4 & NO4 & EN4 & CR4 & IR4 & IZ4 & HO4
                       & DT4 & HRf4 & HKf4 & HLf4).
      eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
      intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done. cbv beta.
      (* ---- the model: the hooked MEM result against J6U's ---- *)
      pose proof (InflateInvCall.zcall_NO _ ZC) as HNO. cbn [zc_avail_out] in HNO.
      pose proof TW3 as TW3'. destruct TW3' as (sp0 & s00 & cx00 & rx00 & L00 & T3). cbv zeta in T3.
      destruct T3 as (_ & _ & EQL & _ & _ & EL00 & _ & _ & _ & _ & _ & _ & SRx & RIv & _).
      rewrite EL2 in EQL. injection EQL as Ex Ec Er. subst s00 cx00 rx00.
      assert (EL0' : L00 = L0).
      { rewrite EL0 in EL00. apply (f_equal (fun w => is_length (w_s w))) in EL00. exact (eq_sym EL00). }
      subst L00. clear TW TW3.
      assert (L0R : 0 <= L0 < 2 ^ 32).
      { unfold InflateInv.SRNGq in SRx. decompose [and] SRx. change (is_length (iset_length s0x4 L0)) with L0 in *. lia. }
      unfold InflateInv.RINV in RIv.
      cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
      destruct RIv as (_ & _ & _ & _ & RL0' & _ & Rin & Rlo & _).
      match type of E10 with context [Infl6Cp.cL ?v _ _ _] => set (vD := v) in * end.
      assert (HI : ir_in rx = InflCtx6p.cv_NI vD - 4).
      { unfold vD, ICallN6hp.cvDh, ICall6hp.cvWh. cbn [InflCtx6p.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32) by (cbn [zc_avail_out] in Rlo; lia).
      set (sx := iset_length s0x4 L0) in *.
      destruct (ZiInflDP.lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, InflatePHead.whd (mkW s0x4 cx rx) (is_head sT))).
      { rewrite InflateHmBridge.went_W1M.
        replace (InflateInvApi.W1M sT (icall_of_zcall (mkZCall inb out_cap z)))
          with (InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))) (is_head sT))
          by (rewrite <- InflateIeqHW.W1M_head, InflateIeqH.ih_head_head, InflateIeqH.ih_head_eta; reflexivity).
        rewrite (InflatePHead.inf_loop_head ivar_16 flush), EL2. reflexivity. }
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp _ CARi ZC N4' SQ ELp ELt) as ((ZEQ & SQR) & EDT).
      rewrite lv_pre_whd in ZEQ, SQR, EDT.
      (* ed.2: was cbn [fst snd]; one hypothesis per rewrite (a `rewrite ?e in H1, H2, H3` stops repeating once one of
         them has no instance left, which left a `snd (_, _)` in ZEQ) *)
      rewrite ?pair_fst_eq, ?pair_snd_eq in ZEQ. rewrite ?pair_fst_eq, ?pair_snd_eq in SQR.
      rewrite ?pair_fst_eq, ?pair_snd_eq in EDT.
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      (*               ed.2: `rewrite E` in the goal only (was a `->` subst) and the pair equations (was cbn [fst snd]) *)
      { destruct SRL as [E | (l & E & _ & Ll)]; rewrite E; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len, ?pair_fst_eq, ?pair_snd_eq. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply ZiInflDP.live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [E | (l & E & _ & _)]; rewrite E; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len. apply pair_snd_eq. }
      assert (NHL : InflateIeq.hlen_live MEM = true -> False) by (intros X; vm_compute in X; discriminate X).
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => False_ind _ (NHL X)) SQR) as SQJ0. cbn [fst] in SQJ0.
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      (* the post's twin: J6U's MEM exit with the model's head *)
      set (sJ := iset_head (iset_mode (Infl6Cp.sL (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) MEM) (is_head ist)).
      assert (EsJ : sJ = iset_length (iset_mode (iset_head (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))) (is_head sT)) MEM) L0).
      { unfold sJ. rewrite <- LS. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len. cbn [fst]. rewrite EHD.
        destruct (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))); reflexivity. }
      assert (SQJ : InflateIeq.SEQ (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) sJ).
      { rewrite EsJ. apply SEQ_set_length_r; [exact SQJ0|]. intros [X|X]; [rewrite ZiInflDP.live_length_mem0 in X; discriminate X|].
        exfalso. change (InflateIeq.hlen_live MEM = true) in X. vm_compute in X. discriminate X. }
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6Cp.cL vD (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len, pair_snd_eq. symmetry.   (* ed.2: was cbn [snd] *)
        (*               ed.2: EDT reaches zret_eq's premise by the zr_strm_zret equation, not by kernel conversion *)
        apply ZiInflHmU.zret_eq; [exact ZEQ | rewrite !zr_strm_zret; exact EDT]. }
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      rewrite <- EZ in E10, EN4, CR4, IZ4, HO4, DT4.
      (* the model result's facts at the would-be grant *)
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as RGp.
      rewrite ELp in RGp. cbn [snd] in RGp.
      assert (NN : InflateHmBridge.lv_so flush wp (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) <> None).
      { unfold InflateHmBridge.lv_so. destruct (InflateHmBridge.lv_need flush wp); [| discriminate].
        destruct (is_window_blk (fst (InflateHmBridge.lv_pre wp))); discriminate. }
      assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                (mkZCall inb out_cap z) flush))
                    = zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)).
      { rewrite (InflateHmBridge.inflate_p_went ivar_16 _ ist (mkZCall inb out_cap z) flush Hc), ELp. cbv beta iota.
        rewrite <- (InflateHmBridge.leave_same flush wp _ RGp NN).
        destruct (InflateHmBridge.lv_so flush wp _) as [s'|]; [reflexivity| exfalso; exact (NN eq_refl)]. }
      (*               ed.2: by the zr_*_rc equations (a `reflexivity` here cost the kernel 0.8 s each) *)
      assert (ZS1 : zr_strm (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_strm zr)
        by (unfold zr; rewrite ESN; apply zr_strm_rc).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; apply zr_output_rc).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _ & _).
      assert (ASKt : snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some items)
        by (rewrite EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & WCT & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush sT (mkZCall inb out_cap z) UT ZC N4' WCT) as RGt.
      destruct (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 sT (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans items RGt ASKt AEB)
        as (wh' & wp' & hd1' & items' & _ & _ & ELt' & SRt & RUNt).
      rewrite ELt in ELt'. injection ELt' as Ewp. subst wp'.
      pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_fa G0) sT (mkZCall inb out_cap z) flush hd _ _ _ eq_refl
                    ZC N4' RUNt CART) as CW.
      cbn [fst] in CW.
      assert (CARJ : InflateCarDef.CAR sJ).
      { rewrite EsJ. clear RUNt. destruct SRt as [-> | (l & -> & _ & _)].
        - rewrite lv_pre_whd in CW. cbn [fst] in CW.
          apply InflateCarInflate.car_set_length; [exact CW| apply ZiInflDP.live_length_mem0| exact L0R].
        - rewrite InflateHmBridge.lv_pre_len, lv_pre_whd in CW. cbn [fst] in CW. rewrite InflateCarInflate.mode_length in CW.
          pose proof (InflateCarInflate.car_set_length _ L0 CW (ZiInflDP.live_length_mem _ _) L0R) as C2.
          rewrite length_length in C2. exact C2. }
      assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
      assert (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT).
      { pose proof (ZiInflDP.ibw_sL_mem sx (Infl6Bp.cR cx rx) rx) as I1.
        pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went (iset_head sT 0) (mkZCall inb out_cap z))) as K.
        rewrite ZiInflHmU.ibw_went in K. rewrite InflateHmBridge.went_W1M, EL2 in K. cbn [snd w_s] in K.
        unfold sJ. rewrite ibw_head, I1. unfold sx. rewrite ibw_len, K. apply ibw_head. }
      (* ---- the exit registers: ra, sp, a0 = rc, the callee-saved of the entry ---- *)
      assert (KP : forall r, In r FL_KEEP ->
                PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                   y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
        by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
      assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
      assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
      assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
      assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inlk)).
      subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
      replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
      2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
          pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
          rewrite Z_to_bv_bv_unsigned. exact ERP. }
      (* ---- J6U's writes after the hook: the state block only ---- *)
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
      pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
        as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6p.wz, FlGen6p.iblocks, FlGen6p.FL_ISTATE_N.
        cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (SHI : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (first [clear - RS1 RS2 RS3 RS4 RS5 ES ENS S0 SI S47; lia | lia]).
      assert (DJ4 : forall A0 n, AddrP.img_lo <= A0 -> A0 + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. clear - SHI H1 H2 H3. repeat split; lia. }
      assert (OFF4 : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. clear - SHI Ha. repeat split; lia. }
      unfold zi_hook_post.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd, ZiInflDP.sd_blocks_selfD; reflexivity|].
      split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
      split; [intros b []|].
      split; [constructor|].
      split; [cbn; first [exact I | constructor | reflexivity]|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app].
        eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
        unfold W4. constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]]|].
        { first [clear - ES ENS S0 SI S47 RS1 RS2 RS3 RS4 RS5; lia | lia]. }
        constructor. }
      split; [reflexivity|].
      split.
      { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
        unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
        unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
        split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
      split.
      { assert (LOW : AddrP.img_hi <= lo /\ lo <= bv_unsigned sp - 272) by (first [clear - ATL AL LOSP; lia | lia]).
        exact (stk_after_hook m m1 m3 m4 (LB ++ LBL) lo (bv_unsigned sp) ST (proj1 LOW) (proj2 LOW) WM1 RP3' ST3' WM4). }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
      split.
      { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
        repeat (apply Forall_cons; [cbn [fst snd]; first [clear - SHI ES ENS S0 SI S47 RS1 RS2 RS3 RS4 RS5 AA AH; lia | lia]|]).
        apply Forall_nil. }
      split.
      { eapply rpres_trans.
        { exact (infl_rpres_Rh hdoutR HKf1 HSf1 m1 nout MU1 WM1 NO ESB0 EWB0). }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HXa. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HXa. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| first [clear - Hx ES ENS S0 SI S47; lia | lia]]. }
        repeat split; lia. }
      (* ---- THE P PREDICATE: infl_D_P_h at J6U's exit state ---- *)
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's (as ZiInflDU's D core: the twin's loop
         exit ELt and the leave's first part; the hooked row keeps the model's, ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - rewrite EsJ, ZiKeepRq.rqp_set_length, ZiKeepRq.rqp_set_mode, ZiKeepRq.rqp_set_head, ZiKeepRq.lv_pre_rqp.
          exact (ZiKeepRq.went_loop_rqp _ _ _ _ _ _ ELt).
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      (* infl_D_P_h states the lengths with Prelim's zlength; the facts carry ZIface's: reach its form by a rewrite *)
      assert (ZL : forall l : list Z, ZIface.zlength l = zlength l) by reflexivity.
      rewrite !ZL in IZ4, NO4, CR4.
      (*               (G10 speed,      ENGINE-QED; proof only): from here on no step needs the bodies of the `set`
         definitions, so make them opaque: the kernel then type-checks the 30-argument application below without
         unfolding them (the tail cost 4.3 s of this lemma's 8.8 s Qed in a stub bisection) *)
      try clearbody ist'. try clearbody zr.
      (*               ed.2: IZ4 / DT4 restated with pv, S and Prelim's zlength by izs_norm / dt_norm (as arguments they
         cost the kernel 2.3 s of conversion inside izs_cells) *)
      pose proof (izs_norm pv S _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl IZ4) as IZ4n.
      pose proof (dt_norm pv _ _ _ eq_refl DT4) as DT4n.
      destruct (infl_D_P_h m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3' WM4 IR4 IZ4n DT4n HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      (*                `unfold .. in *` over this ~250-hypothesis context left one kernel cast per changed hypothesis
         (3.3 s of the Qed in a stub bisection); the goal needs NO4 only *)
      split; [exact CR4|]. split; [first [exact (proj2 NO4) | solve [clear - NO4; unfold ZIface.zlength, Prelim.zlength in *; lia]
                                        | unfold ZIface.zlength, Prelim.zlength in *; lia]|].
      split; [intros _; exact (ZiInflHdXP.dp_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                 (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB].
    Qed.
    (* ---- THE G CASE at hp <> 0 (       ,           ; ZiInflWP.infl_G_core over the header layer,       's D core as
       the header template) ---- *)

    (* a fact lia must not case-split (g-residue's hd, LEARNINGS-DROP       ): exact still sees through it *)
    Definition hidep (P : Prop) : Prop := P.

    (** the entry header's footprint lies in its ranges (hfp6_ranges at the entry record itself) *)
    Lemma hfp6_entry : forall zz, InflHdSp.hfp6 hp hb hd zz ->
      exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros zz Hz. unfold InflHdSp.hfp6, InflHdSp.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz. destruct (GzHeader.gzh_extra hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. lia.
      - revert Hz. destruct (GzHeader.gzh_name hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz. destruct (GzHeader.gzh_comment hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    (** the G post's P half at hp (ZiInflWP.infl_G_P): J6U's exit state, the model's head put on it, the grant's block
        as the window, the head witness hp *)
    Lemma infl_G_P_h : forall (m1 m3 m4 : mem) (pst3 : PState) (q : bptr) (A items : Z) (ist' : inflate_state)
        (zr : ZRet) (n' : Z) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> is_self_blk sJ = is_self_blk sT ->
      is_window_blk sJ = Some (Z.to_N (d_alloc_n d)) -> arr_len (is_window sJ) = items ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 -> 0 <= items <= 2 ^ 23 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> wmono psegs m3 m4 ->
      RHEAP pst3 ((q, A, req_fa items 1) :: LB ++ LBL) m3 -> wr_at psegs m3 (A + HOOK_HDR) items ->
      FL_IREP m4 (IP pv S (A + HOOK_HDR)) (iset_head sJ hp) ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds DPImg.psegs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (map fst [(Z.to_N (d_alloc_n d), (q, req_fa items 1))] ++ inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
                           ([(q, A, req_fa items 1)] ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      intros m1 m3 m4 pst3 q A items ist' zr n' sJ CARJ EHJ SBJ WBJ LN SQJ RQJ W0 IB WM1 RP3 WM4 HP3 WRW3 IR4 IZ4 DT4 HO4
             OL MSG Q1 Q2 Q3 Q4 PVI PVR OUI OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6p.ip_p FlGen6p.ip_strm FlGen6p.ip_w] in SCJ, WCJ, WLJ.
      assert (HWA : A + HOOK_HDR <> 0) by (unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
      assert (BNEW : Z.to_N (d_alloc_n d) <> is_self_blk sT).
      { intros E. pose proof IDS as (IDF & _). pose proof (ZiInflWP.bmap_key _ _ _ _ LBS) as K. rewrite <- E in K.
        apply in_map_iff in K. destruct K as (x0 & Ex0 & Hx0). rewrite Forall_forall in IDF.
        pose proof (IDF x0 Hx0) as L0. cbv beta in L0. rewrite Ex0, Z2N.id in L0 by lia. lia. }
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrP.img_lo \/ AddrP.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - (*               (G10 speed): the off-image fact and y's range are all it needs (10.0 s u at zr12) *)
          unfold hook_X, PAEF_BLOCK. first [solve [clear - HO Hy; lia] | lia]. }
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWP.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| first [solve [clear - ES ENS; lia] | lia]]).
      assert (SO : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWP.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWP.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWP.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (WRW : wr_at psegs m4 (A + HOOK_HDR) items) by exact (wr_at_transport psegs m3 m4 _ _ WRW3 WM4).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { intros R k HRk Hk.
        exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk
                 ltac:(first [solve [clear - ATL LOSP AL; lia] | solve [clear - RA1 RA2 RA4 Hk ATL LOSP AL; lia] | lia])). }
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { assert (WBT : is_window_blk sT = None) by (apply (proj1 V4); exact W0).
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        assert (E1 : is_window_blk ist = None) by (clear - EWB0 WBT; congruence).
        assert (E2 : is_window_blk ist' = Some (Z.to_N (d_alloc_n d))) by (clear - EWBq WBJ; congruence).
        assert (E3 : is_self_blk ist' = is_self_blk ist) by (clear - ESBq SBJ ESB0; congruence).
        unfold inf_blks. rewrite E1, E2, E3. cbn [map fst app oblk]. apply perm_swap. }
      split.
      { unfold srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, (A + HOOK_HDR), hp.
        replace (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
          with ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d) by reflexivity.
        change ([(q, A, req_fa items 1)] ++ LBL) with ((q, A, req_fa items 1) :: LBL).
        unfold ZiRepP.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarP.isk_ranges_of_car _ CARJ)|].
        split.
        { unfold ZiRepP.isk_blocks_hz. rewrite SBJ, WBJ, LN. split.
          - exists blkS. cbn [bmap]. rewrite (proj2 (N.eqb_neq _ _) BNEW). split; [exact LBS|].
            unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR, IS_SIZE, ISLayout.isl_SIZE. first [solve [clear - ES ENS; lia] | lia].
          - cbn [ZRepP.ogrant_at_hz]. exists (q, A, req_fa items 1). cbn [bmap]. rewrite N.eqb_refl.
            split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa, ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia. }
        split.
        { unfold ZiRepP.isk_wr, IS_SIZE, ISLayout.isl_SIZE. rewrite LN.
          split; [exact (ZiInflWP.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros _; exact WRW| exact (ZiInflWP.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepP.isk_apart. rewrite LN. split; [exact APS|]. intros _.
          pose proof (FRA pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)) as F1.
          pose proof (FRA S 7176 RS ltac:(lia)) as F2.
          unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR. split; lia. }
        apply ZiInflWP.isk_inv_new; [exact CARJ| exact V1| exact V2| exact V3| rewrite WBJ; discriminate| exact HWA| |].
        - rewrite LN. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. first [solve [clear - RA1 RA2 RA3 RA4 RA5 HWA AH AL; lia] | lia].
        - rewrite LN. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. first [solve [clear - RA1 RA2 RA3 RA4 RA5 HWA AH AL; lia] | lia]. }
      split; [exact CUJ|].
      destruct (ZiInflWP.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** the entry header's buffers are short (hrep's obuf_cells0 bounds them by 2^16) *)
    Lemma hshort_hd : ZiHdKept.hshort hd.
    Proof.
      pose proof HR as (_ & _ & OX & ON & OCm).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold ZtHrepP.obuf_cells0 in OX, ON, OCm.
      split; [| split].
      - destruct (GzHeader.gzh_extra hd); [destruct OX as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_name hd); [destruct ON as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_comment hd); [destruct OCm as (p & _ & _ & _ & _ & L & _); lia| exact I].
    Qed.

    (** F3 for the resume after the grant: ICall6Bhp.inflate_fl_inbh with J6U's header frame narrowed to the call's
        exit record (as infl_JWhN narrows the W run's); a named premise of the case until F3 lands *)
    Definition inbh_narrow_stmt : Prop :=
      forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (R0 RW regs : bvmap 5 word) (mem0 : mem)
             (q : FlGen6p.iptrs) (s : inflate_state) (zc : ZCall) (f sp0 ra0 inp0 outp0 zcl fa ff w sz : Z) (b : Prog.blk)
             (hp0 : Z) (hb0 : InflHdSp.hbufs) (hd0 : GzHeader.gz_header),
        ICall6hp.TWFH R0 RW q inp0 outp0 s zc f fa ff sz mem0 hp0 hb0 hd0 ->
        (forall x, InflHdSp.hfp6 hp0 hb0 hd0 x -> ~ (w <= x < w + sz)) ->
        FlGen6p.rkeep RW regs FlGen6p.FL_KEEP -> getr R0 2 = Z_to_bv 64 sp0 -> getr R0 1 = Z_to_bv 64 ra0 ->
        getr regs 10 = Z_to_bv 64 w -> getr regs 2 = Z_to_bv 64 (sp0 - FL_ZWD) ->
        zcl + FlGen6p.FL_FRA <= sp0 -> sp0 <= 2 ^ 47 -> InflRod6p.rod6p_clear mem0 ->
        ExSmallIface.blk_okz DPImg.psegs mem0 FlGen6p.FL_IMG_TOP zcl w sz ->
        ExSmallIface.all_apart ((w, sz) :: (sp0 - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (FlGen6p.ip_strm q, 112)
                                :: (outp0, zc_avail_out zc) :: (inp0 - 4, zlength (zc_input zc) + 4)
                                :: FlGen6p.iblocks q (2 ^ is_wbits s)) ->
        InflCallC.postc_stmt ->
        let hdx := snd (snd (InflateHead.inf_loop_h ivar_16 f
                               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))) in
        exists (regs' : bvmap 5 word) (mem' : mem) (nout : Z) (g : Z -> Z) (sh : inflate_state),
          let s' := fst (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          let r := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          InflateHmBridge.brel (sh, r) (s', r)
          /\ (forall o, 0 <= o < sz -> g o = ICall6Bp.mbyte mem0 (w + o))
          /\ OC.msteps DPImg.psegs (@OP.mkst fx regs (Z_to_bv 64 FL_A_ZB) mem0 (OP.seg_rom DPImg.psegs))
                                      (@OP.mkst fx regs' (Z_to_bv 64 ra0) mem' (OP.seg_rom DPImg.psegs))
          /\ 0 <= nout <= zc_avail_out zc
          /\ Frame.frame_mod mem0 mem'
               (((Z_to_bv 64 (sp0 - FL_IFR), FL_IFR) :: (Z_to_bv 64 (FlGen6p.ip_strm q), 112) :: (Z_to_bv 64 outp0, nout)
                   :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP (FlGen6p.ip_strm q) (FlGen6p.ip_p q) w) sz))
                ++ ICall6hp.hregs6 hp0 hb0 hdx)
          /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp0 /\ getr regs' 1 = Z_to_bv 64 ra0
          /\ FlGen6p.rkeep R0 regs' FlGen6p.FL_KEEP
          /\ (nout = zlength (zr_output r) /\ - 4 <= zr_consumed r <= zlength (zc_input zc)
              /\ FL_IREP mem' (FlGen6p.IP (FlGen6p.ip_strm q) (FlGen6p.ip_p q) w) (iset_head sh hp0)
              /\ izs_cells FL_MSGA mem' (FlGen6p.ip_strm q) (inp0 + zr_consumed r) (zlength (zc_input zc) - zr_consumed r)
                   (outp0 + nout) (zc_avail_out zc - nout) (zr_strm r) (FlGen6p.ip_p q) fa ff
              /\ ExSmallIface.holds DPImg.psegs mem' outp0 (zr_output r)
              /\ MemRel.cell DPImg.psegs mem' (FlGen6p.ip_strm q + 88) 4 (zs_data_type (zr_strm r)))
          /\ InflHdSp.hrep6 mem' hp0 hb0 hdx /\ ZiHdKept.hrel hd0 hdx
          (* F2: the machine's exit length is the header run's *)
          /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 f
               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))))).

    (** the ROM side at the hook's return (ZiInflWP.infl_W_rod3 over the header's writes, which are off the image) *)
    Lemma infl_W_rod3_h : forall (m1 m3 : mem) (nout : Z),
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdoutR)) m m1 ->
      ZiHdKept.hrel hd hdoutR -> ZiHdKept.hshort hdoutR ->
      rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> mem_inv psegs m3 -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> 0 <= nout ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> nout <= out_cap ->
      InflRod6p.rod6p_clear m3.
    Proof.
      intros m1 m3 nout MU HREL' HSH' RP MI3 URO PVI PV0 N0 (OP0 & OUI) NO.
      pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_P in LOSP.
      pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      unfold ZSTRM_SIZE' in PVI.
      apply ZiInflLiftP.dp_rod6; [exact MI3|].
      intros a Ha. unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
      assert (Ra : 0 <= a < 2 ^ 64) by lia.
      assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) a).
      { right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      unfold SymEx2Expr.zw. change (Z_to_bv 64 a) with (wa a).
      rewrite (proj1 (RP a Ra CL NXa)). rewrite MU.
      - exact (URO a Ha).
      - rewrite wa_unsigned by lia. apply outside_app2.
        + unfold wl0. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia.
        + apply outside_all. intros iv Hiv Hin.
          destruct (hregs_facts hdoutR HREL' HSH' iv Hiv) as (_ & _ & HO & _). lia.
    Qed.

    (** THE G CASE at hp <> 0: the hooked run asks, the schedule grants (ZiInflWP.infl_G_core over the header layer:
              's narrowed W run, F3 for the resume as inbh_narrow_stmt, the model's header record by M1) *)
    Lemma infl_G_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      inbh_narrow_stmt -> InflCallC.postc_stmt -> zalloc_hook_granted -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      infl_JWhN sz ->
      (*       's L1 apartness (infl_L1_R's APX) and the pristine RELRO at entry *)
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT)) ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      infl_goal_h.
    Proof.
      intros ans sz INBN POSTC ZAG IDH CARi HLq HI0 ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmWU.hm_ask_grant req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB) as (x & items & Esz & IR32 & RUN & BR & _).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      (* the model's header record is J6U's (M1) *)
      assert (HD : snd x = hdoutR).
      { rewrite (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ x Hc RUN).
        rewrite InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWP.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply evt_done.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 272)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the W run's exit record: the header kept and short; the window's size *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
      (* the hook grants: one raw malloc *)
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := items) (size := 1);
          [exact HPRE| lia| lia| unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia| exact AEB]. }
      cbv beta. intros r pst3 ms3 HRg. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HRg|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A
                  & E4 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4.
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 272)) = bv_unsigned sp - 272) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      (* J6U's resume from the hook's return (F3: inflate_fl_inbh narrowed), the grant's block as the window *)
      set (RH := mkR (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                     t3' t4' t5' t6').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl)) as RB.
      pose proof RB as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      try rewrite Z.mul_1_r in RA1. try rewrite Z.mul_1_r in RA2. try rewrite Z.mul_1_r in RA3.
      try rewrite Z.mul_1_r in RA4. try rewrite Z.mul_1_r in RA5.
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { intros R k HRk Hk.
        exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk
                 ltac:(first [solve [clear - ATL LOSP AL; lia] | solve [clear - RA1 RA2 RA4 Hk ATL LOSP AL; lia] | lia])). }
      edestruct (INBN (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6p.IP pv S W) (iset_head sT 0) (mkZCall inb out_cap z) flush
                   (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (A + HOOK_HDR)
                   items (Z.to_N (d_alloc_n d)) hp hb hd) as (regs4 & m4 & nout4 & g4 & sh & INB).
      14: {
        cbv zeta in INB.
        destruct INB as (BRJ & Eg & MS4 & NO4 & FM4 & E10 & E2' & E1' & RK4 & (EN4 & CR4 & IR4 & IZ4 & HO4 & DT4) & HRf4 & HKf4 & HLF4).
        fold hdoutR in FM4, HRf4, HKf4.
        assert (EPC : ret_pc (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
          by (rewrite ret_pc_even by (unfold H_updwinP.P_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
        rewrite EPC. fold RH.
        eapply evt_cut; [| intros ms' H'; exact H'].
        eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
        intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
        apply evt_done. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta.
        (* ---- the model: the hooked result against J6U's resume of the head-erased twin ---- *)
        assert (AQ : InflateIeqHarness.AQ (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4)))
          by (cbn; reflexivity).
        destruct (InflateIeq16.SEQ_INFL16G _ _ ist sT (mkZCall inb out_cap z) flush AQ CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
        pose proof (InflatePHead.inflate_p_head ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush 0) as EHP.
        pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK0 & _ & _ & IVT).
        pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush
                      CART ZC N4') as CARJ.
        pose proof (InflateIeq16.inflate_p_keephead ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
          as KHJ.
        assert (ASKJ : snd (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
                       = Some items)
          by (rewrite EASK; rewrite (ZiInflWP.inflate_p_ask ivar_16 _ ans); exact ASK).
        pose proof (ZiInflWP.inflate_p_ask_ibw ivar_16 (Z.to_N (d_alloc_n d)) g4 sT (mkZCall inb out_cap z) flush items ASKJ)
          as IBJ.
        set (pM := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                     flush) in *.
        destruct (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
          as [[sTs zT] aT] eqn:EPT.
        cbn [fst snd] in EASK, ZEQ, SQR, EDT, EHP, CARJ, KHJ, ASKJ, IBJ.
        rewrite EHP in BRJ, E10, EN4, CR4, IZ4, HO4, DT4. cbn [fst snd] in BRJ, E10, EN4, CR4, IZ4, HO4, DT4.
        destruct IBJ as (SBJ0 & WBJ0 & LNJ). rewrite ?EPT in SBJ0, WBJ0, LNJ. cbn [fst snd] in SBJ0, WBJ0, LNJ.
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HD |- *. subst hd'.
        pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
        assert (EZ : zT = zr) by (rewrite (ZiInflHmU.zret_eq _ zT ZEQ EDT); exact (eq_sym BR4)).
        (* F1 at hp <> 0: a NAME / COMMENT exit's length is J6U's header loop's (hltie_hp), so the resume's (F2) *)
        assert (HLT : InflateIeq.hlen_live (is_mode ist') = true -> is_length sh = is_length ist').
        { intros HM. rewrite HLF4. symmetry.
          exact (hltie_hp flush ist sT (mkZCall inb out_cap z) hd hp _ _ _ _ IDH CARi ZC N4' SQ HLq HI0 HP0 Hc RUN HM). }
        rewrite EZ in E10, EN4, CR4, IZ4, HO4, DT4.
        cbv zeta in MR. fold pM in MR. rewrite <- BR4 in MR.
        destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
        (* the post's twin: the machine's exit state with the model's head *)
        destruct BRJ as (B1 & B2 & B3 & _). cbn [fst snd] in B1, B2, B3.
        assert (Eh : sh = iset_length (iset_head sTs 0) (is_length sh)).
        { rewrite <- (ZiInflHmU.iset_length_eta0 sh) at 1.
          change (iset_length sh (is_length sh)) with (iset_length (iset_length sh 0) (is_length sh)). rewrite B1. reflexivity. }
        assert (EHI : is_head sTs = is_head ist) by (rewrite KHJ; exact EHD).
        set (sJ := iset_head sh (is_head ist)).
        assert (EsJ : sJ = iset_length sTs (is_length sh)).
        { unfold sJ. rewrite Eh at 1. rewrite <- EHI. destruct sTs; reflexivity. }
        assert (SQJ' : InflateIeq.SEQ ist' sJ).
        { rewrite EsJ. apply (SEQ_relen (ist', zr) _ sTs (is_length sh) BR SQR). cbn [fst].
          destruct (InflateIeq.hlen_live (is_mode ist')) eqn:HH; [intros _; exact (HLT eq_refl)|].
          intros [XL|XH]; [| discriminate XH].
          (* off NAME / COMMENT: the live length, the plain run's, the twin's and the machine's *)
          pose proof BR as (B1' & B2' & _). cbn [fst] in B1', B2'.
          set (P := fst (fst pM)) in *.
          assert (XP : InflateIeq.live_length P = true).
          { change (InflateIeq.live_length (iset_length P 0) = true). rewrite <- B1'. exact XL. }
          pose proof SQR as (CS & _ & SL & _).
          assert (XT : InflateIeq.live_length sTs = true).
          { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in CS.
            replace (is_mode sTs) with (is_mode P) by congruence. replace (is_flags sTs) with (is_flags P) by congruence.
            exact XP. }
          transitivity (is_length sTs); [exact (B2 XT)|]. rewrite (B2' XP). exact (SL (or_introl XP)). }
        assert (CARsh : InflateCarDef.CAR sh) by exact (InflateCarInflate.car_brel sh (iset_head sTs 0) CARJ B1 B2 B3).
        assert (CARsJ : InflateCarDef.CAR sJ) by exact CARsh.
        assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
        assert (SBJ : is_self_blk sJ = is_self_blk sT) by (rewrite EsJ; exact SBJ0).
        assert (WBJ : is_window_blk sJ = Some (Z.to_N (d_alloc_n d))) by (rewrite EsJ; exact WBJ0).
        pose proof IR4 as ((_ & _ & _ & _ & _ & _ & WLJ) & _ & _). cbn [FlGen6p.ip_w] in WLJ.
        assert (LN : arr_len (is_window sJ) = items).
        { assert (HWA : A + HOOK_HDR <> 0) by (unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
          pose proof (WLJ HWA) as E. change (is_window (iset_head sh hp)) with (is_window sJ) in E.
          change (is_wbits (iset_head sh hp)) with (is_wbits sJ) in E.
          pose proof CARsJ as (_ & _ & W15 & _).
          assert (LB0 : 0 <= arr_len (is_window sJ) < 2 ^ 32).
          { rewrite E. destruct (Z_lt_le_dec (is_wbits sJ) 0) as [Hn|Hn]; [rewrite (Z.pow_neg_r 2 _ Hn); lia|].
            split; [apply Z.pow_nonneg; lia|]. apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia| lia]. }
          rewrite LNJ. rewrite EsJ in LB0 |- *. cbn [is_window iset_length] in LB0 |- *.
          unfold mul32. rewrite Z.mul_1_r. symmetry. apply wrap32_id. exact LB0. }
        clear WLJ B2 B3.
        (* ---- the exit registers: ra, sp, a0 = rc, the callee-saved of the entry ---- *)
        assert (KP : forall r, In r FL_KEEP ->
                  PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                     y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
          by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
        assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
        assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
        assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
        assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inlk)).
        subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
        replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
        2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
            pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
            rewrite Z_to_bv_bv_unsigned. exact ERP. }
        (* ---- J6U's writes after the hook: frame, z_stream, output, state block, the grant's window, the header ---- *)
        change (hidep (hp <> 0)) in HP0. change (hidep (is_head ist <> 0)) in HI0.
        change (hidep (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4)) in INI.
        destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
        pose proof (@ATOP_hi rc) as AH.
        pose proof BLK0 as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        pose proof IVT as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        destruct OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB. cbn [zc_avail_out zc_input] in NO4.
        assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        set (LHo := U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdoutR)).
        set (W4 := [(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout4); (S, S + 7176);
                    (A + HOOK_HDR, A + HOOK_HDR + items)] ++ LHo).
        assert (MU4' : munch W4 m3 m4).
        { revert MU4. unfold U2Kit.fm_ivs at 1. rewrite map_app. fold LHo.
          unfold FlGen6p.wz, FlGen6p.iblocks, FlGen6p.FL_ISTATE_N, FL_IFR.
          cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm].
          replace (A + HOOK_HDR =? 0) with false by (symmetry; apply Z.eqb_neq; unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
          cbn [map fst snd app]. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          (*               (G10 speed): each side condition's lia over the range facts (3.5 s u at zr12); fallback kept;
             ed.2: one rewrite per sentence (the single `rewrite !` sentence read 2.05 s u at load 219) *)
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          rewrite ?unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia]).
          replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU. }
        assert (FO4 : Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W4).
        { unfold W4. apply Forall_app. split.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 RA5 LOSP ATL
                                                                    AL AH AA PVI OUI OP0 NO4; unfold hidep in *; lia] | lia]|]).
            apply Forall_nil.
          - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)))). }
        assert (DJ4 : forall A0 n, AddrP.img_lo <= A0 -> A0 + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W4 A0 n)
          by (intros A0 n H1 H2 H3; exact (disjoint_offimg _ A0 n FO4 H1 H2 H3)).
        assert (OFF4 : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside W4 a)
          by (intros a Ha; exact (outside_offimg _ a FO4 Ha)).
        (* the off-image disjunctions are now in DJ4 / OFF4: hide them from lia *)
        change (hidep (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)) in PVI.
        change (hidep (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp)) in OUI.
        change (hidep (A + (32 + items) <= AddrP.img_lo \/ AddrP.img_hi <= A)) in RA5.
        change (hidep (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)) in SI.
        change (hidep (blk_addr blkS + blk_size blkS <= AddrP.img_lo \/ AddrP.img_hi <= blk_addr blkS)) in RS5.
        unfold zi_hook_post.
        exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv3.
        exists [(Z.to_N (d_alloc_n d), (q, req_fa items 1))], [(q, A, req_fa items 1)], (@nil N), LBL.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact RCV|].
        split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
        split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
        split; [intros b [E|[]]; cbn [fst] in E; subst b; unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia;
                rewrite Z2N.id by lia; lia|].
        split; [constructor; [intros []| constructor]|].
        split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
        split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
        split.
        { cbn [app]. eapply RHEAP_perm; [| apply Permutation_middle].
          eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
          assert (INC : forall b, In b LB -> In b ((q, A, req_fa items 1) :: LB ++ LBL))
            by (intros b Hb; right; apply in_or_app; left; exact Hb).
          assert (INC2 : forall b, In b (LB ++ LBL) -> In b ((q, A, req_fa items 1) :: LB ++ LBL))
            by (intros b Hb; right; exact Hb).
          unfold W4. apply Forall_app. split.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            constructor; [left; cbn [fst]; lia|].
            constructor; [exact (@ZiInflWP.rcw_of_range rc LB _ (bv_unsigned sp) pv 112 112 PVR INC ltac:(lia) ltac:(lia))|].
            constructor; [exact (@ZiInflWP.rcw_of_range rc (LB ++ LBL) _ (bv_unsigned sp) outp out_cap nout4 OUTR INC2 ltac:(lia)
                                   ltac:(lia))|].
            constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
            constructor; [right; right; exists (q, A, req_fa items 1); split; [left; reflexivity|];
                          cbn [fst snd blk_addr blk_size]; unfold req_fa; lia|].
            constructor.
          - apply Forall_forall. intros iv Hiv. destruct (proj1 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)) as [H|[H|(b & Hb & H1)]];
              [left; exact H| right; left; exact H| right; right; exists b; split; [right; exact Hb| exact H1]]. }
        split; [exact SO3|].
        split.
        { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
          unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
          unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
          split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          exists rest3. split; [exact RL3|].
          eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
        split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
        split.
        { assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
          assert (ST3h : stk psegs m3 (bv_unsigned sp - 272) (bv_unsigned sp)).
          { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
            destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
            assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) a) by (left; lia).
            assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
            destruct (RP3' a ltac:(lia) CLa NXa) as (E3 & W3).
            split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
          apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
          exact (stk_merge psegs m3 lo (bv_unsigned sp - 272) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
        split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split.
        { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4. apply Forall_app. split.
          - unfold hidep in PVI, OUI, RA5, SI. unfold RAUXV_CELL, ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            repeat (apply Forall_cons; [cbn [fst snd];
              first [solve [clear - PVI OUI RA1 RA2 RA4 RA5 SI S0 RS1 RS2 RS4 ES ENS LOSP ATL AL AH AA SPAB AB PVAB OAB OP0 NO4
                                   OCAP; lia] | lia]|]).
            apply Forall_nil.
          - apply Forall_forall. intros iv Hiv. destruct (hregs_facts hdoutR HKf1 HSf1 iv Hiv) as (_ & _ & HO & HB & _).
            unfold RAUXV_CELL. split; [exact HB| lia]. }
        split.
        { (* every client cell outside the statement's write set: the entry .. the call (      's infl_rpres_Rh), the
             hook (its rpres, hook_X inside zi2X), the resume (J6U's writes: X, the header's at the exit record, or the
             fresh grant) *)
          eapply rpres_trans.
          { exact (infl_rpres_Rh hdoutR HKf1 HSf1 m1 nout MU1 WM1 NO ESB0 EWB0). }
          eapply rpres_trans.
          { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
          eapply rpres_of_munch'; [exact MU4'| exact WM4|].
          intros a Ha HC HXo. unfold W4. apply outside_app2.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. cbn [outside].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FA. unfold req_fa in FA.
            assert (XP : ~ (pv <= a < pv + 112)).
            { intros Hx. apply HXo. left. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. clear - Hx. lia. }
            assert (XO : ~ (outp <= a < outp + nout4)) by (intros Hx; apply HXo; right; right; left; clear - Hx NO4; lia).
            assert (XS : ~ (S <= a < S + 7176)).
            { intros Hx. apply HXo. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
              split; [rewrite <- ESB0; exact LBS| clear - Hx ES ENS; lia]. }
            assert (XF : bv_unsigned sp <= a \/ a < bv_unsigned sp - 416).
            { destruct HC as [H|[H|(b & Hb & H1)]]; [left; lia| right; lia|].
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1' & B2' & B3' & B4' & B5'). right; lia. }
            split; [intros Hx; clear - XF Hx; lia|]. split; [exact XP|]. split; [exact XO|]. split; [exact XS|].
            split; [intros Hx; clear - FA Hx; lia | exact I].
          - apply outside_all. intros iv Hiv Hin. apply HXo. right; right; right; left.
            split; [exact HP0| exact (proj1 (proj2 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)) a Hin)]. }
        (* ---- THE P PREDICATE: infl_G_P_h at J6U's exit state, the header at the exit record ---- *)
        assert (WRW3 : wr_at psegs m3 (A + HOOK_HDR) items).
        { pose proof BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
          rewrite Z.mul_1_r in WRB. exact WRB. }
        rewrite EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
        (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's (the twin: the plain run's state on sT
           up to its length, EsJ; the model: the hooked row, ZtKeepQ.ihm_rq) *)
        assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
        { transitivity (ZiSeqR.rqp sT).
          - rewrite EsJ, ZiKeepRq.rqp_set_length.
            pose proof (ZiKeepRq.inflate_p_rqp ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) as K.
            rewrite EPT in K. exact K.
          - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
        pose proof (fun n' => infl_G_P_h m1 m3 m4 pst3 q A items ist' zr n' sJ CARsJ EHJ SBJ WBJ LN SQJ' RQJ W0 IB WM1 RP3' WM4 HP3
                                WRW3 IR4 IZ4 DT4 HO4 ltac:(unfold ZIface.zlength, Prelim.zlength in *; lia) MSG Q1 Q2 Q3 Q4
                                PVI PVR OUI OUTR (proj1 OCAP)) as GP.
        split; [reflexivity|]. split; [exact (proj1 (GP 0))|]. split; [exact (proj1 (proj2 (GP _)))|].
        split; [exact (proj1 (proj2 (proj2 (GP 0))))|]. split; [exact (proj2 (proj2 (proj2 (GP 0))))|].
        split; [exact CR4|]. split; [unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [intros _; exact (ZiInflHdXP.dp_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                   (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB]. }
      - rewrite unsigned_lit in RP3, ST3 by lia.
        exact (infl_W_twf3_h regs' items m1 m3 TW RP3 ST3 PVI PVR OPL OUTR INI INR).
      - (* the grant lies outside the entry header's footprint (a fresh block, apart from every client range) *)
        intros zz Hz Hin. destruct (hfp6_entry zz Hz) as (r & Hr & Hzr). destruct (HH2 r Hr) as (RC & _ & _ & _).
        pose proof (FRA (fst r) (snd r) (ZiInflWP.rcr_widen _ _ _ _ _ RC LIB) ltac:(lia)). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in Hin. lia.
      - intros rr Hr. rewrite ER. unfold FL_KEEP in Hr. cbn [In] in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr.
      - change (PropExec.getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned.
      - change (PropExec.getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned.
      - reflexivity.
      - reflexivity.
      - unfold FL_FRA. lia.
      - lia.
      - rewrite unsigned_lit in RP3 by lia.
        exact (infl_W_rod3_h m1 m3 nout MU1 HKf1 HSf1 RP3 MI3 URO PVI PV0 ltac:(lia) OPL ltac:(lia)).
      - (* the window block: the grant's body, in a heap block off the image *)
        destruct BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
        rewrite Z.mul_1_r in WRB.
        apply (ZiInflLiftP.dp_blk_okz ZRepP.HOOK_HDR
                 (fun b' => if (b' =? Z.to_N (d_alloc_n d))%N then Some (q, A, req_fa items 1) else None)
                 (Z.to_N (d_alloc_n d)) m3 (A + HOOK_HDR) items).
        + intros b' blk Hb. destruct (b' =? Z.to_N (d_alloc_n d))%N; [injection Hb as <-; exact RB| discriminate Hb].
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; reflexivity.
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia.
        + exists (q, A, req_fa items 1). rewrite N.eqb_refl. split; [reflexivity|].
          cbn [blk_addr blk_size fst snd]. unfold req_fa, ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia.
        + lia.
        + exact WRB.
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia.
      - (* the grant apart from the frame, the z_stream, the output, the input and the state block *)
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
        cbn [all_apart]. split; [| exact APX].
        unfold FlGen6p.iblocks, FlGen6p.FL_ISTATE_N. cbn [FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm zc_avail_out zc_input].
        rewrite W0. cbn [Z.eqb app apart_from_all]. unfold ExSmallIface.apart, ZRepP.HOOK_HDR, HookP.HOOK_HDR, FlGen6p.FL_FRA.
        split; [left; lia|].
        split; [destruct (FRA pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)); [left| right]; unfold ZSTRM_SIZE' in *; lia|].
        split; [destruct (FRA outp out_cap OUTR ltac:(lia)); [left| right]; lia|].
        split; [destruct (FRA (inp - 4) (zlength inb + 4) (ZiInflWP.rcr_widen _ _ _ _ _ INR LIB) ltac:(unfold zlength in *; lia));
                [left| right]; unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [| exact I].
        assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176).
        { right; right. exists blkS. split; [apply in_or_app; right; exact INS| lia]. }
        destruct (FRA S 7176 RS ltac:(lia)); [left| right]; lia.
      - exact POSTC.
    Qed.
  End RPostH.
  End Case.
End ZiInflRH.
