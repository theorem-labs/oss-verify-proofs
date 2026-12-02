(** * DU/Zi/HookGU: one zalloc through the stream's hook, denied or granted, over a hook instance (      , Part D, C3,
              ;            C3's hook part with unit-d). The hook-generic inflate lift (ZiInfl*HkU) takes these two
    statements for its instance [hi] (ZiStmtHkU.hook_inst).
    The laid fa forms (HookRawU, dsl.c's fa hooks) and zc forms (ZcHookU, zlib's zcalloc) differ in two places; the
    generic form takes the weaker side of each:
    - a denied run may change errno (zc's ENOMEM: errv'; fa keeps errv);
    - a granted run returns A + hdr, and the 8-byte size cell at A is there only when hdr <> 0 (fa: hdr 32 and the cell;
      zc: hdr 0, none).
    The pre (HookRawU.hook_preR) and the tick (dd_tick) are the laid ones. The bridges from both laid forms are below. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiStmtHkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Exec.   (* evt_mono *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the facts of an instance the generic inflate lift uses where the fa proofs had fa's concrete values: the block header
    (0 .. 32, a multiple of 16), the two entry pcs (nonzero, the zalloc entry even), the window's request
    (updatewindow's zalloc(2^wbits, 1) asks hdr + 2^wbits), and the zalloc write set inside fa's (zc's is fa's first
    half). A class, so the lift's lemmas find it in their callers' context. *)
Class HkOk (hi : ZiStmtHkU.hook_inst) : Prop := {
  hk_hdr_ok : 0 <= ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi) <= 32 /\ ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi) mod 16 = 0;
  hk_za_ok : 0 < ZRepU.hk_za (ZiStmtHkU.hi_kind hi) < 2 ^ 64;
  hk_zf_ok : 0 < ZRepU.hk_zf (ZiStmtHkU.hi_kind hi) < 2 ^ 64;
  hk_za_even : ZRepU.hk_za (ZiStmtHkU.hi_kind hi) mod 2 = 0;
  hk_req1 : forall n, 0 <= n <= 2 ^ 23 -> ZiStmtHkU.hi_req hi n 1 = ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi) + n;
  hk_x_sub : forall a, ZiStmtHkU.hi_X hi a -> HookU.hook_X a }.

Section HookGU.
  Context {rc : runConstT}.
  Variable hi : ZiStmtHkU.hook_inst.
  #[local] Abbreviation zaH := (ZRepU.hk_za (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi)).

  (** denied: NULL back at ra, the tick advanced, errno any, every client address outside [hi_X] kept *)
  Definition zalloc_hook_denied_g : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      allocinj_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = true ->
      evt psegs
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (errv' : word),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (ret_pc ra) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ RHEAP st LB m' /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
           /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
           /\ rpres LB (bv_unsigned sp) (ZiStmtHkU.hi_X hi) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegs)).

  (** granted: one [raw_malloc (hi_req items size)]; on a block, back at ra with A + hdr, the block at the front of the
      list, its body at A + hdr, the size cell at A when there is a header *)
  Definition zalloc_hook_granted_g : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      allocinj_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = false ->
      implM psegs (raw_malloc (ZiStmtHkU.hi_req hi items size)) st
        (fun r st' ms' => match r with
           | None => True
           | Some q =>
               evt psegs
                 (fun ms'' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
                                     (fc' : bv 32) (m' : mem) (errv' : word) (A : Z),
                    ms'' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + hdrH)) a1' a2' a3' a4' a5' a6' a7'
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             FR' (ret_pc ra) fc' None m' (seg_rom psegs)
                    /\ frm0 fc' /\ RHEAP st' ((q, A, ZiStmtHkU.hi_req hi items size) :: LB) m' /\ ps_so st' = ps_so st
                    /\ (hdrH <> 0 -> rw_cells psegs m' A [C8 (Z_to_bv 64 (items * size))])
                    /\ (exists body, rw_cells psegs m' (A + hdrH) [CB (Z.to_nat (items * size)) body])
                    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
                    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv']
                    /\ rauxv_ok m' ab /\ rpres LB (bv_unsigned sp) (ZiStmtHkU.hi_X hi) m m')
                 ms'
           end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegs)).
End HookGU.

(** ** the bridges: fa (HookRawU) and zc (ZcHookU) are instances *)
Section Bridges.
  Context {rc : runConstT}.

  Lemma zalloc_hook_denied_g_fa : zalloc_hook_denied -> zalloc_hook_denied_g ZiStmtHkU.HI_FA.
  Proof.
    intros D. unfold zalloc_hook_denied_g. intros until errv. intros PRE HI HS HN HB.
    eapply Exec.evt_mono; [exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                     t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB)|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & POST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv. exact POST.
  Qed.

  Lemma zalloc_hook_granted_g_fa : zalloc_hook_granted -> zalloc_hook_granted_g ZiStmtHkU.HI_FA.
  Proof.
    intros G. unfold zalloc_hook_granted_g. intros until errv. intros PRE HI HS HN HB.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB)|].
    intros [q|] st' ms' K; [|exact I].
    eapply Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                 & A & EMS & F0 & HP & SO & HC & BODY & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv', A.
    split; [exact EMS|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros _; exact HC|]. split; [exact BODY| exact REST].
  Qed.

  Lemma zalloc_hook_denied_g_zc : ZcHookU.zc_zalloc_denied -> zalloc_hook_denied_g ZiStmtHkU.HI_ZC.
  Proof.
    intros D. unfold zalloc_hook_denied_g. intros until errv. intros PRE HI HS HN HB.
    exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS ltac:(cbn in HN; lia) HB).
  Qed.

  Lemma zalloc_hook_granted_g_zc : ZcHookU.zc_zalloc_granted -> zalloc_hook_granted_g ZiStmtHkU.HI_ZC.
  Proof.
    intros G. unfold zalloc_hook_granted_g. intros until errv. intros PRE HI HS HN HB.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS ltac:(cbn in HN; lia) HB)|].
    intros [q|] st' ms' K; [|exact I].
    eapply Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                 & A & EMS & F0 & HP & SO & BODY & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv', A.
    cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC ZRepU.HK_ZC ZRepU.hk_hdr ZiStmtHkU.hi_req ZiStmtHkU.hi_X].
    rewrite !Z.add_0_r.
    split; [exact EMS|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros N0; exfalso; apply N0; reflexivity|]. split; [exact BODY| exact REST].
  Qed.
End Bridges.

(** ** the two instances' facts *)
#[global] Instance hk_ok_fa : HkOk ZiStmtHkU.HI_FA.
Proof.
  constructor; cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_FA ZRepU.HK_FA ZRepU.hk_hdr ZRepU.hk_za ZRepU.hk_zf
                    ZiStmtHkU.hi_req ZiStmtHkU.hi_X]; unfold HookU.HOOK_HDR.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - intros n Hn. unfold req_fa. lia.
  - intros a Ha. exact Ha.
Qed.

#[global] Instance hk_ok_zc : HkOk ZiStmtHkU.HI_ZC.
Proof.
  constructor; cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC ZRepU.HK_ZC ZRepU.hk_hdr ZRepU.hk_za ZRepU.hk_zf
                    ZiStmtHkU.hi_req ZiStmtHkU.hi_X].
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - intros n Hn. destruct (ZcHookU.zc_req n 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & E). rewrite E. lia.
  - intros a Ha. unfold ZcHookU.zc_X in Ha. unfold HookU.hook_X. left. exact Ha.
Qed.
