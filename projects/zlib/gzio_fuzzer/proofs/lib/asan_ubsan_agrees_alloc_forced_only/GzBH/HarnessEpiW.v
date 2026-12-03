(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsBW GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessAfterP HarnessEpiP HarnessLoopX HarnessWI HarnessBridgeW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section EpiW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option (gzst ptr DS IS) -> Z.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Variables (wr_ok rd_eof : St -> Z -> Prop).
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Variable cl_push : Cl -> Z * nat -> Cl.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis CLAWS : client_laws env frame client.

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMAW := (ImplMAW.implMAW bsegs nstep obsF).

(** gzclose: S2's refund-form [gzclose_stmtAr] at the write side's credit terms, and its credit within the table's
    entry ([CR_CLOSE]), as HarnessEpiP's. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Hypothesis GZCLOSE : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis PC_CLOSE : pc_of FGzclose = HW_GZCLOSE.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.
Hypothesis NB_CLOSE : forall f s mo, wnobits nstep (gzclose gops gfuel f s) mo.
(** remove in word form (GzAH/HarnessBridgeW's [remove_stmtMW]): one bit where its unlinkat may refuse
    at its entry, none elsewhere. *)
Hypothesis REMOVEW : remove_stmtMW gops hops addr env frame cl_live cl_frames RT nstep.

(** HarnessEpiP's [epi_headA] in word form. *)
Lemma epi_headW : forall (cc : Cl) (s : St) (m : mem) (Σ : rts RT) (lo usp sp1 f file : Z) (fx : option G)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config) (B : Type) (K : @M St B) (Q : B -> St -> config -> Prop),
  envA Σ cc s m (owned fx) (wz (sp1 - 96)) tp lo -> In (f, 2%nat) (cl_frames cc) -> 0 <= f ->
  D_defs.ERRNO_A + 4 <= f ->
  gzf s m file fx -> mode_ok fx -> api_ok fx -> gz_room fx 0 ->
  rw_cells bsegs m (sp1 + 64) [C8 (wz (f + 32))] -> rw_cells bsegs m (sp1 + 72) [C8 (wz file)] ->
  rw_cells bsegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) -> (forall s0 sp0, client cc s0 sp0 D_defs.ERRNO_A 4) ->
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  lo + stack_of FGzclose <= sp1 - 96 -> lo + RT_STACK <= sp1 - 96 -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  sp1 - 96 <= rt_ceil RT Σ ->
  stk bsegs m lo (sp1 - 96) -> ART RT Σ m ->
  (length (rt_frames RT Σ) + fk_of FGzclose <= FRAMES_MAX)%nat -> hpot fx + cr_of FGzclose <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose) <= LIVE_MAX ->
  frm0 fc -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom bsegs))) cf ->
  (forall (st2 : St) (m2 : mem) (Σ2 : rts RT) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F2 : bvmap 5 word) (fc2 : bv 32) (cf2 : config),
     envA Σ2 cc st2 m2 [] (wz (sp1 - 96)) tp lo -> frame cc s st2 m m2 (wz (sp1 - 96)) ERRNO_IV ->
     (exists v, rw_cells bsegs m2 D_defs.ERRNO_A [C4 v]) ->
     ART RT Σ2 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (sp1 - 96) -> frm0 fc2 ->
     rt_frames RT Σ2 = rt_frames RT Σ -> rt_credit RT Σ - (hpot fx + cr_of FGzclose) <= rt_credit RT Σ2 ->
     rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
     (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv_of FGzclose)%nat ->
     ASTA RT Σ2 (fun _ => True)
       (eq (MS (mkR (wz HW_RA_ER) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) a0' a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F2 (ret_pc (wz HW_RA_ER)) fc2 None m2 (seg_rom bsegs))) cf2 ->
     implMAW K st2 Q cf2) ->
  implMAW
    (gbind gops (gzclose gops gfuel fx) (fun _ => gbind gops (remove_path gops hops GZIO_NAME) (fun _ => K))) s Q cf.
Proof.
  intros until Q. intros ENV INF FPOS FERR GZF MOK API ROOM C64 C72 NAME (ve & ENO) ERRC S32 SPL SPU U47 LOS LOR LSP CEX STK
    ART0 BFK BCR BLV FRM FDO MST HA HK.
  pose proof (CR_CLOSE_A fx ROOM MOK API) as CC.
  pose proof CLAWS as (_ & L_ckeep & _).
  assert (EU : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (A16 : (sp1 - 96) mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _).
  pose proof Hpush as (_ & _ & _ & _ & _ & _ & _ & LFC & _).
  pose proof errno_below as EB.
  pose proof ENV as (E0 & _).
  unfold RT_STACK in LOR.
  (* the exit: the handle, gzclose's entry *)
  eapply (implMAW_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_exit_call usp sp1 file); first [exact C72 | lia]. }
  intros c1 Hc1.
  pose proof (GZCLOSE fx file ROOM MOK API) as HC.
  rewrite GBIND.
  eapply (implMAW_callAr0 RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HC.
  - intros mo. exact (NB_CLOSE fx s mo).
  - exact ENV.
  - split; [split; [exact GZF | reflexivity] |].
    split; [intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ E0)|].
    split; [intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ E0)| exists ve; exact ENO].
  - constructor.
  - rewrite EU. lia.
  - rewrite EU. exact A16.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact ART0.
  - split; [rewrite EU; exact STK|]. split; [exact LSP|]. split; [rewrite EU; unfold RT_STACK; lia|].
    split; [rewrite EU; unfold USTACK_TOP; lia|]. rewrite EU. exact A16.
  - rewrite EU. exact CEX.
  - exact BFK.
  - lia.
  - exact BLV.
  - rewrite PC_CLOSE. exact Hc1.
  - intros r s1 cf1 (Σ1 & HA1 & FRS1 & CR1 & SP01 & VS1 & LV1 & _).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 HA1) as (ms1 & (POST1 & RA1) & HA1'). clear HA1.
    destruct POST1 as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F1
                       & fc1 & m1 & -> & FRM1 & ENV1 & FR1 & _ & (_ & _ & NONE1 & (ve1 & ENO1))).
    cbn [ms_mem] in RA1. destruct RA1 as (ART1 & MI1 & STK1). rewrite EU in STK1.
    cbv beta in ENV1. rewrite NONE1 in ENV1.
    change (Gz.GzContracts.owned dblocks iblocks None) with (@nil (ptr * Z)) in ENV1.
    (* the handle is gone, so the refund is 0; the cost is within its potential and the table's entry (CR_CLOSE_A) *)
    rewrite NONE1 in CR1. cbn [cr_backo] in CR1.
    (* the name survives gzclose: it is in the fake frame, which cc owns, apart from errno *)
    assert (NAME1 : bytes_at bsegs m1 (f + 32) (gz_bytes (GZIO_NAME ++ [0]))).
    { assert (R1 : rw_cells bsegs m1 (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
      { apply (rw_cells_agree_nw bsegs m m1 _ _ NAME). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply (LFC cc s s1 m m1 _ ERRNO_IV f 2%nat x FR1 INF FPOS).
        - left. change (fs_size 2) with 256. lia.
        - apply errno_out. right. lia. }
      pose proof (rw_cells_bytes m1 _ _ R1) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
      exact RB. }
    (* the name's slot survives gzclose: it is above the call's sp *)
    assert (C64_1 : rw_cells bsegs m1 (sp1 + 64) [C8 (wz (f + 32))]).
    { apply (rw_cells_agree_nw bsegs m m1 _ _ C64). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply (L_above cc s s1 m m1 (wz (sp1 - 96)) ERRNO_IV x FR1); [rewrite EU; lia |].
      apply errno_out. right. unfold SEGTOP_A in *. lia. }
    (* gzclose's return: remove's entry *)
    eapply (implMAW_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1));
      [exact mat_stable_true| exact (asta_pin RT Σ1 _ _ cf1 HA1')| |].
    { intros ms <-. apply (hwp_ec_ret usp sp1 f); first [exact C64_1 | lia]. }
    intros c2 Hc2. cbv beta. rewrite GBIND.
    eapply (implMAW_callAW RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact (REMOVEW [] (f + 32)).
    + exact ENV1.
    + split; [reflexivity|]. split; [exact NAME1 | exists ve1; exact ENO1].
    + constructor.
    + rewrite EU. lia.
    + rewrite EU. exact A16.
    + exact FRM1.
    + exact (pin_fdfs_only (fun _ => True) (cfg_model cf1) fdfs_only_true).
    + exact (pin_mat_stable (fun _ => True) (cfg_model cf1) mat_stable_true).
    + exact ART1.
    + split; [rewrite EU; exact STK1|]. split; [rewrite SP01; exact LSP|]. split; [rewrite EU; unfold RT_STACK; lia|].
      split; [rewrite EU; unfold USTACK_TOP; lia|]. rewrite EU. exact A16.
    + rewrite EU, (rt_ceil_vsh RT _ _ VS1). exact CEX.
    + rewrite FRS1. lia.
    + lia.
    + lia.
    + exact Hc2.
    + intros rr st2 cf2 (Σ2 & HA2 & FRS2 & CR2 & SP02 & VS2 & LV2 & _).
      destruct (ASTA_unpack RT Σ2 _ _ cf2 HA2) as (ms2 & (POST2 & RA2) & HA2'). clear HA2.
      destruct POST2 as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & F2
                         & fc2 & m2 & -> & FRM2 & ENV2 & FR2 & _ & ENO2).
      cbn [ms_mem] in RA2. destruct RA2 as (ART2 & MI2 & STK2). rewrite EU in STK2.
      cbv beta in ENV2, ENO2.
      apply (HK st2 m2 Σ2 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b F2 fc2 cf2 ENV2
               (L_trans cc s s1 st2 m m1 m2 _ ERRNO_IV FR1 FR2) ENO2 ART2 MI2 STK2 FRM2).
      * rewrite FRS2. exact FRS1.
      * lia.
      * rewrite SP02. exact SP01.
      * rewrite VS2. exact VS1.
      * lia.
      * exact HA2'.
Qed.

(** ** The epilogue from the loop's exit *)

Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
(** gzclose's live chunks and what a handle owns fit the harness's live room together (HarnessEpiP's [LV_CLOSE],
    [OWN26]). *)
Hypothesis LV_CLOSE : (lv_of FGzclose <= 24)%nat.
Hypothesis OWN26 : forall f : option G, (length (owned f) <= 26)%nat.
Hypothesis LAWCL : law_A_cl env cl_live.

Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).
Local Notation exitA :=
  (exitA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

Hypothesis TAIL : epi_tailA gops hops addr env frame cl_live cl_frames RT nstep cl_push.
(** The tail's tree reads no bit ([h_vla_close] is a return at GzSt's g_vla_close). *)
Hypothesis NB_TAIL : forall (stop : bool) s mo,
  wnobits nstep (gbind gops (h_vla_close hops) (fun _ => gret gops (if stop then -1 else 0)) s) mo.


(** HarnessEpiP's [credit_fs], over this Section's [CRED]. *)
Lemma credit_fsW : forall (fs : list gz_fn) (fn : gz_fn), (length fs <= 3)%nat ->
  HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs) + cr_of fn <= FUZZ_CR_GZ.
Proof.
  intros fs fn L. pose proof CRED as (P & BU).
  pose proof (proj2 (P fn)) as Pn.
  destruct fs as [|a [|b [|d [|e fs']]]]; cbn [map fold_right length] in *.
  - pose proof (BU fn fn fn fn). lia.
  - pose proof (BU a fn fn fn). lia.
  - pose proof (BU a b fn fn). lia.
  - pose proof (BU a b d fn). lia.
  - lia.
Qed.

(** HarnessEpiP's [epi_proof] in word form, from HarnessLoopX's exit world [exitA] (the both image has no
    weaker exit world, so the ASan text's [epi_j_proof] is [epi_proof] here). *)
Theorem epi_W : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (fx : option G) (stop : bool) (s : St) (cf : config),
  exitA c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh (fx, stop) s cf ->
  implMAW (epikP gops hops gfuel (fx, stop)) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf.
  intros (i & fs & m & Σ & file & dp & rest & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3v & s4v
          & s5v & s6v & s7v & s8v & s9v & s11v & t3 & t4 & t5 & t6 & F & fc & HW & FRM & ROOM & HI & HA).
  cbn [fst snd] in HW, ROOM, HA.
  pose proof HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & HCP & _ & _ & _ & _ & _
                    & _ & _ & HSP & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK & FRS & SP0 & LFS & CR
                    & LV & BSP & BFK & BCR & BLV & _ & NFA & VSA & V12 & CEA & _).
  pose proof HCP as ((j0 & j16 & j1 & w8 & FRC & _) & REST).
  pose proof REST as (_ & _ & _ & _ & _ & NM & _ & _ & _ & _ & ENO).
  pose proof Hpush as (P_live & P_frames & _ & _ & P_frout & _ & _ & P_keep & P_err).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof (STKB FGzclose) as SK.
  pose proof CRED as (CP & _).
  pose proof (CP FGzclose) as (FKC & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 0x40000 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 0x800000000000) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 256 <= lo) by (pose proof FLO as B; pose proof BSP as B'; lia).
  assert (EU : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* the name's cell and the handle's, from the frame's first run; the cell at sp1 + 8 is not read (live8 may be
     false: the empty-input exit) *)
  destruct (hwa_frame_c64 m sp1 f j0 j16 j1 w8 (wz file) FRC) as (C64f & C72f).
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P_frames; left; reflexivity).
  unfold GzBH.HarnessDefsP.epikP. cbv beta iota.
  eapply epi_headW with (cc := cl_push c (f, 2%nat)) (m := m) (Σ := Σ) (lo := lo) (usp := usp) (sp1 := sp1) (f := f)
    (file := file) (PMc := fun _ => True).
  - exact ENV.
  - exact INF.
  - lia.
  - (* errno lies in the image's statics, below the fake frame *)
    pose proof (af_frames_align RT AF Σ m f 2%nat ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & SGf0).
    pose proof errno_below as EB0. lia.
  - exact GZF.
  - exact MOK.
  - exact API.
  - exact ROOM.
  - exact C64f.
  - exact C72f.
  - exact NM.
  - exact ENO.
  - intros s0' sp0'. exact (P_err (cl_push c (f, 2%nat)) s0' sp0').
  - exact S32.
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ in SK. lia.
  - unfold RT_STACK. lia.
  - rewrite SP0. exact BSP.
  - rewrite (hw_ceil RT Σ0 Σ sp1 vsh VSA V12 ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). lia.
  - exact STK.
  - exact ARTm.
  - rewrite FRS. cbn [length]. unfold FUZZ_FK_GZ in BFK, FKC. lia.
  - pose proof (credit_fsW fs FGzclose ltac:(lia)) as CF. lia.
  - (* the live chunks at gzclose's entry: the client's, live at the entry, and the handle's own (env_A) *)
    pose proof ENV as (_ & _ & _ & _ & _ & LE). rewrite P_live in LE.
    pose proof ENV0 as (E0 & _ & _ & INC0 & _).
    pose proof (NoDup_incl_length (LAWCL _ _ _ _ _ _ _ E0) INC0) as L0.
    pose proof (OWN26 fx) as OW. pose proof LV_CLOSE as LC. unfold FUZZ_LIVE_GZ in BLV. lia.
  - exact FRM.
  - exact fdfs_only_true.
  - exact mat_stable_true.
  - exact HA.
  - intros s2 m2 Σ2 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F2 fc2 cf2 ENV2 FR2 ENO2 ART2 MI2 STK2
      FRM2 FRS2 CR2 SP02 VS2 LV2 HA2.
    (* the frame since the entry, at c *)
    assert (FR2u : frame (cl_push c (f, 2%nat)) s s2 m m2 (wz usp) ERRNO_IV).
    { apply (L_mono _ s s2 m m2 (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV FR2); [rewrite EU, EUU; lia | intros x Hx; exact Hx]. }
    pose proof (L_trans c s0st s s2 m00 m m2 (wz usp) ERRNO_IV FR (P_frout c (f, 2%nat) s s2 m m2 (wz usp) ERRNO_IV FR2u))
      as FR'.
    (* errno lies in the image's statics, below the stack, the fake frame and its shadow *)
    pose proof (af_frames_align RT AF Σ m f 2%nat ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & SGf).
    pose proof errno_below as EB.
    (* the cells: above sp, or in the fake frame and its shadow, which the pushed client owns *)
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHF : shad (f + fs_size 2) = f ≫ 3 + 2147450880 + 32).
    { change (fs_size 2) with 256. rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia).
      unfold shad, SHB. rewrite E3. reflexivity. }
    assert (CELLS2 : hcellsP m2 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i))
                       (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)).
    { apply (hwa_cells_agree m m2 usp sp1 f file _ _ HCP); [| exact ENO2 | lia].
      intros x [Hx | [Hx | Hx]].
      - apply (L_above _ s s2 m m2 (wz (sp1 - 96)) ERRNO_IV x FR2); [rewrite EU; lia |].
        apply errno_out. right. unfold SEGTOP_A in *. lia.
      - apply (P_keep _ s s2 m m2 _ ERRNO_IV f 2%nat x FR2 INF ltac:(lia)).
        + left. change (fs_size 2) with 256. lia.
        + apply errno_out. right. lia.
      - apply (P_keep _ s s2 m m2 _ ERRNO_IV f 2%nat x FR2 INF ltac:(lia)).
        + right. rewrite SHF. unfold shad, SHB. rewrite E3 in Hx |- *. lia.
        + apply errno_out. right. rewrite E3 in Hx. unfold SEGTOP_A in *. Z.div_mod_to_equations. lia. }
    (* the live chunks: none owned now, so at most the client's, which were live at the entry *)
    assert (LVE : (length (rt_live RT Σ2) <= length (rt_live RT Σ0))%nat).
    { pose proof ENV2 as (_ & _ & _ & _ & _ & L2). rewrite P_live in L2. cbn [length] in L2.
      pose proof ENV0 as (E0 & _ & _ & INC0 & _).
      pose proof (NoDup_incl_length (LAWCL _ _ _ _ _ _ _ E0) INC0) as L0. lia. }
    apply (implMAWk_implMAW bsegs nstep obsF 0).
    apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB_TAIL stop s2 (cfg_model cf2)) |].
    apply (proj1 TAIL c s0st m00 Σ0 lo usp gp tp sp1 f vsh s2 m2 Σ2 stop file _ ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o
             s9o s10o s11o t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3v s4v s5v s6v s7v s8v s9v s11v t3' t4' t5' t6' F2
             fc2 cf2 ENV0 ART0 FR' ENV2 CELLS2 HSP S32 U16 LOU UT F0 F64 FLO FHI ART2 MI2 STK2).
    + rewrite FRS2. exact FRS.
    + rewrite SP02. exact SP0.
    + exact BSP.
    + pose proof (credit_fsW fs FGzclose ltac:(lia)) as CF. lia.
    + exact LVE.
    + exact NFA.
    + rewrite VS2. exact VSA.
    + exact V12.
    + exact CEA.
    + exact FRM2.
    + exact HA2.
Qed.

End EpiW.
