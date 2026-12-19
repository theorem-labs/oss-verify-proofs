(** * MgU.MgH.MgTop — minigzip H-ubsan U4 (       , 2026-11-04): LLVMFuzzerTestOneInput at the UBSan image MU
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
      (0x16d48) refines [mg_fuzz_one].  The plain MgH/MgTop re-walked:                   (pcs),                 (the
      frame layout and s4, mechanical),                   --only=top (the callees' MU hypotheses), then by hand:
      - the mode build: "wb" and mode[2] = 0 are stored before the load of data[0], behind UBSan's null check on data
        (beqz s0) and wrap check on mode + 2 (against -2); each mode[3] arm behind a wrap check on mode + 3 (against
        -4); the checks are rewrites ([ubchk_or_lit], MgU/Lib/UbChk), never [if_lit] over sp0;
      - the read-back loop: s4 = ~data (set before the loop), its wrap check on data + off ([ubchk_lxor_ltu]);
      - the six saves (s4 is new) and the epilogue's sixth load.
    The rest of this comment is the plain file's, with MU's layout.

    The frame (16464 bytes below the entry sp0, sp2 = sp0 - 16464): junk [sp2, sp2 + 12), buf[16384] at sp2 + 12,
    the mode area (20 bytes) at sp2 + 16396 (the mode string at its start, memset's 17 zeros from its byte 3), the
    saves s4 s3 s2 s1 s0 ra at sp0 - 48.  The prologue probes three pages (as gz_compress does).  The size check
    (1 <= size <= MG_MAXSIZE), fopen(IN_NAME, "w") (perror and 0 on NULL), fwrite(data, 1, size, f), fclose(f) (the
    "failed fclose" line), the mode from data[0], file_compress(IN_NAME, mode) (MgFc), file_uncompress(OUT_NAME) (MgFu)
    when it gave 0, fopen(IN_NAME, "rb") (perror and 0 on NULL), memset(buf, 0, 16384), the read-back loop (fread,
    ferror, bcmp; __assert_fail on a mismatch, where the model's [massert] is [munr]), fclose(f) (the "failed fclose"
    line), 0.  The callees are MgCallees' / MgCallees2' / MgCallees3' shapes (Section hypotheses until their bridges
    land), MgGzopenRo's gzopen on a rodata path, and F_memset's memset. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzContractsE GzEnvLaws GzWrite
  GzLib GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOpsMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgProbe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgGzopenRo.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzClose GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require GzLibPS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzwriteMgES.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import UbChk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** U4: a branch the stepper left as an [if].  UBSan's wrap checks against -2 / -4 over a symbolic address are
    REWRITES (MgU/Lib/UbChk; [if_lit] would vm_compute a condition over sp0); a literal condition is [if_lit]'s,
    under a timeout, so a check of a form not listed fails fast with its pc printed instead of hanging. *)
Local Ltac if_const :=
  lazymatch goal with
  | |- evt ?s ?Q (MS ?R ?F (if false then _ else ?B) ?fc ?rv ?mm ?ro) => change (evt s Q (MS R F B fc rv mm ro))
  | |- evt ?s ?Q (MS ?R ?F (if true then ?A else _) ?fc ?rv ?mm ?ro) => change (evt s Q (MS R F A fc rv mm ro))
  | |- evt ?s ?Q (MS ?R ?F (if negb false then ?A else _) ?fc ?rv ?mm ?ro) => change (evt s Q (MS R F A fc rv mm ro))
  | |- evt ?s ?Q (MS ?R ?F (if negb true then _ else ?B) ?fc ?rv ?mm ?ro) => change (evt s Q (MS R F B fc rv mm ro))
  end.

Local Ltac ubchk_or_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_ltu (Z_to_bv 64 (-4)) _ then _ else _) _ _ _ _) =>
      rewrite ubchk_m4_ltu by lia; try if_const
  | |- evt _ _ (MS _ _ (if negb (bv_ltu (Z_to_bv 64 (-4)) _) then _ else _) _ _ _ _) =>
      rewrite ubchk_m4_ltu by lia; try if_const
  | |- evt _ _ (MS _ _ (if bv_ltu _ (Z_to_bv 64 (-2)) then _ else _) _ _ _ _) =>
      rewrite ubchk_ltu_m2 by lia; try if_const
  | |- evt _ _ (MS _ _ (if negb (bv_ltu _ (Z_to_bv 64 (-2))) then _ else _) _ _ _ _) =>
      rewrite ubchk_ltu_m2 by lia; try if_const
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) =>
      lazymatch pc with
      | (if _ then _ else _) => first [timeout 60 if_lit | (idtac "UBCHK pc:" pc; fail 1 "UBCHK: no rule")] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
      | _ => idtac
      end
  | _ => idtac
  end.

(** The three stack probes at 0x16d64: as gz_compress's ([MgU.MgH.MgGzc.mg_probe3'], the same nine instructions). *)
Lemma top_probe3' : forall (P : machine_state -> Prop) (m0 m : mem) (lo hi S0 : Z)
    (ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> lo <= S0 - 12288 -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m -> munch [(lo, hi)] m0 m -> wmono usegs m0 m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 12288)) gp tp t0 t1 t2 s0v s1v a0 a1 (wz 4096) a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x40)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros P m0 m lo hi S0 ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
    t3 t4 t5 t6 F fc HLO HT HROOM HTOP ST MI MU WM K.
  (* page 1 *)
  zstep. step.
  remember (S0 + - (4096)) as A1 eqn:EA1.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A1 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  (* page 2 *)
  zstep. step.
  remember (A1 + - (4096)) as A2 eqn:EA2.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A2 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  (* page 3 *)
  zstep. step.
  remember (A2 + - (4096)) as A3 eqn:EA3.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A3 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  subst A3 A2 A1.
  replace (S0 + - (4096) + - (4096) + - (4096)) with (S0 - 12288) by lia.
  apply K; assumption.
Qed.

Lemma top_probe3 : forall (P : machine_state -> Prop) (m : mem) (lo hi S0 : Z)
    (ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> lo <= S0 - 12288 -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m m' -> wmono usegs m m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 12288)) gp tp t0 t1 t2 s0v s1v a0 a1 (wz 4096) a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x40)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros P m lo hi S0 ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
    t3 t4 t5 t6 F fc HLO HT HROOM HTOP ST MI K.
  apply (top_probe3' P m m lo hi S0); try assumption.
  - apply munch_refl.
  - apply wmono_refl.
Qed.

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
(** U4: the MU callee contracts that MgFc / MgGzc / MgFu / MgGzu take as Section hypotheses, passed on (U2 / U6
    discharge them): strlen's, gzopen's (and its rodata form, MgFu's [mgc_gzopen_ro]), the keep laws, the write
    handle's gzwrite / gzclose / gzerror, the read handle's gzclose / gzread / gzerror. *)
Hypothesis br_strlenW_u : forall cstk : gz_callee -> Z, MgU.GzP.GzLibPS.strlen_cspec cstk gaddr genvW gframeW.
Hypothesis grM_gzopen_u : forall vs : list Z -> list gz_arg -> option (list Z),
  gzopen_stmt usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
    gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW.
Hypothesis HGO_u : forall vs : list Z -> list gz_arg -> option (list Z), MgU.MgH.MgFu.mgc_gzopen_ro vs.
(** U4: the gz handle's representation keeps under unchanged memory, at MU.  The plain proofs (DInstance.zrdf_keep,
    IInstRSi.zriPI_keep) are stated at the plain image; their MU forms come with U2 / U6's instance. *)
Hypothesis grW_zrd_keep_law : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks.
Hypothesis grW_zri_keep_law : zri_keep_law usegs gaddr (IInstRUi.zriUI gaddr) gr_iblocks.
(** U4: the write handle's callees at MU, as Section hypotheses (the plain GzOblMgE / GzErrMgE2 instances are
    stated at [psegs] / MP's pcs).  gzwrite's is the E statement at [gzwrite_pc_u] (MgU/GzC2W/PGzwriteMgES; its MU
    walk from gz_write's contract is owed); gzclose's and gzerror's are U2's (group (B) code).  The E handle's keep
    law (GzOblMgE's grE_zrdE_keep, at [psegs]) likewise. *)
Hypothesis grE_zrdE_keep : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdEU gr_dblocks.
Hypothesis gwE_gzwrite_u : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
  (*        2026-11-12 (zlib 1.4, as MgU/MgH/MgGzc): gzwrite's frame is 32 bytes; the E statement takes     's
     refusal predicate, the instance's [GzBridgesWE.wr_refusedW] *)
  MgU.GzC2W.PGzwriteMgES.gzwrite_stmtE (gr_opsMg vs) gf (32 + MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGz_write) gaddr MgU.GzInst.GzZrdU.gr_zrdU
    (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE
    GzBridgesWE.wr_refusedW.
Hypothesis gwE_gzclose_wr_u : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat)
  (f : option (gzst gptr GDS GISR)) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzclose f
    (gzclose (gr_opsMg vs) gf f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       wclose_ok0 usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ wr_okf wr_okE s f)
    (fun r s' m' a0' =>
       res_file usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
       /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Hypothesis grE_gzerror2_u : forall (vs : list Z -> list gz_arg -> option (list Z)),
  gzerror_stmtH2_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
    gr_i_tout gr_dblocks gr_iblocks genvW gframeW (UGzLeaf.aclient gclientW) src_okf.
Hypothesis gwE_gzerror2_u : forall (vs : list Z -> list gz_arg -> option (list Z))
  (f : option (gzst gptr GDS GISR)) (file E : Z),
  src_okf f ->
  gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzerror f
    (gret (gr_opsMg vs) (gzerror f))
    (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       wfin usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 E
       /\ (E <> 0 -> UGzLeaf.aclient gclientW c s sp E 4 /\ exists v, rw_cells usegs m E [C4 v]))
    (fun r s' m' a0' =>
       wfin usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = Z_to_bv 64 0
          | Some bs => a0' = Z_to_bv 64 (errmsg_at gaddr f)
                       /\ bytes_at usegs m' (errmsg_at gaddr f) (gz_bytes (bs ++ [0]))
          end).
(** U4: gzclose of a read handle at MU (GzOblMg's grM_gzclose_rd at [usegs] / [gzio_pc_u]); U2 proves it. *)
Hypothesis grM_gzclose_rd : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat)
    (f : option (gzst gptr GDS GISR)) (file : Z),
  api_okG f -> (forall g, f = Some g -> g_mode g = GZ_READ) ->
  gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzclose f
    (gzclose (gr_opsMg vs) gf f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
       /\ rd_okG rd_file f s)
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
       /\ rd_afterG usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks rd_file file
            (fst r) s' m'
       /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None)).
(** U4: gzread and gzerror at MU (GzOblMg's grM_gzread, GzErrMgE2's grM_gzerror2); U2 proves them. *)
Hypothesis grM_gzread : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
  MgU.GzR.GzReadContractsGNr.gzread_stmtGN usegs (gr_opsMg vs) gf gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
    gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Hypothesis grM_gzerror2 : forall (vs : list Z -> list gz_arg -> option (list Z)),
  gzerror_stmtH2_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
    gr_i_tout gr_dblocks gr_iblocks genvW gframeW (UGzLeaf.aclient gclientW) api_okG.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable rf : mem -> mfile -> Prop.
Variable errno_is : mem -> Z -> Prop.
Variables stk_fprintf stk_fread stk_ferror stk_fclose_r stk_snprintf stk_strcmp stk_fopen stk_perror stk_unlink
  stk_bcmp : Z.
Hypothesis HER : mgc_errorS stk_fprintf.
Hypothesis HFW : mgc_fwriteL.
Hypothesis HFC : mgc_fclose_wL.
Hypothesis HFR : mgc_fread rf stk_fread.
Hypothesis HFE : mgc_ferror rf stk_ferror.
Hypothesis HFCr : mgc_fclose_r rf stk_fclose_r.
Hypothesis rf_agree : forall m m' f,
  rf m f -> agree_on m m' (RATP - 168) 4 -> agree_on m m' (mf_addr f) FILE_BLOCK -> rf m' f.
Hypothesis HSNss : mgc_snprintf_ss stk_snprintf.
Hypothesis HSN : mgc_snprintf_s stk_snprintf.
Hypothesis HSC : mgc_strcmp stk_strcmp.
Hypothesis HFOr : mgc_fopen_r rf errno_is stk_fopen.
Hypothesis HFOw : mgc_fopen_w errno_is stk_fopen.
Hypothesis HFOwr : mgc_fopen_w_ro errno_is stk_fopen.
Hypothesis HPE : mgc_perror errno_is strerror stk_perror.
Hypothesis HCG : mgc_cant_gzopen stk_fprintf.
Hypothesis HUL : mgc_unlink stk_unlink.
Hypothesis HBC : mgc_bcmp stk_bcmp.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation stack_of := MgU.GzH.GzStackTableMU.gzio_stack_of_mu.
Local Notation owned' := (owned gr_dblocks gr_iblocks).

(**        's msg_short (route (a'), TL 17:19Z), named until it lands in the write handle's [wpre] and the read
    handle's [api_okG]. *)
Hypothesis HMSw : forall (s : GSt) (m : mem) (file : Z) (g : G),
  wpre usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file (Some g) ->
  g_mode g = GZ_WRITE -> msg_okZ g.
Hypothesis HMSr : forall g : G, api_okG (Some g) -> g_mode g = GZ_READ -> msg_okZ g.

(** The stack the top's callees need below sp2. *)
Definition top_room (lo sp2 : Z) : Prop :=
  lo <= sp2 - stk_fopen /\ lo <= sp2 - FWRITE_STACK /\ lo <= sp2 - FCLOSE_STACK /\ lo <= sp2 - stk_fprintf
  /\ lo <= sp2 - stk_perror /\ lo <= sp2 - stk_fread /\ lo <= sp2 - stk_ferror /\ lo <= sp2 - stk_fclose_r
  /\ lo <= sp2 - stk_bcmp
  /\ fc_room stk_fprintf stk_fread stk_ferror stk_fclose_r stk_snprintf stk_fopen stk_perror stk_unlink lo (sp2 - 1072)
  /\ fu_room stk_fprintf stk_snprintf stk_strcmp stk_fopen stk_perror stk_unlink lo (sp2 - 1072)
  /\ lo <= sp2.

(** The frame's cells but buf and the mode area: junk, the five saves (s4 s3 s2 s1 s0 ra at entry). *)
Definition top_cells (m : mem) (sp2 : Z) (r4 r3 r2 r1 r0 rr : word) : Prop :=
  (exists j : list byte, rw_cells usegs m sp2 [CB 12 j])
  /\ rw_cells usegs m (sp2 + 16416) [C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].

(** The top's return: the four saves back, sp back, the open-file list empty, stderr as perror needs it, 0 in a0.
    What it owns after is any list (file_uncompress may leave its gz handle open). *)
Definition top_post (c : gcl) (si : GSt) (mi : mem) (sp0 lo : Z) (ra gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 : word)
    : Z -> GSt -> machine_state -> Prop :=
  fun r s' ms' => exists O' : list (gptr * Z),
    gz_post usegs genvW gframeW ra (wz sp0) gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 c si mi lo FC_X0 []
      (fun _ : Z => O') (fun r s' m' a0' => a0' = wz r /\ ofl_cells m' 0 /\ stderr_wfileE m') r s' ms'.

(** The frame's cells are free stack. *)
Lemma top_cells_stk : forall m sp2 r4 r3 r2 r1 r0 rr,
  top_cells m sp2 r4 r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp2 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp2 + 16396) [CB 20 jm]) -> stk usegs m sp2 (sp2 + 16464).
Proof.
  intros m sp2 r4 r3 r2 r1 r0 rr ((j & Hj) & Hsv) (jb & Hb) (jm & Hm).
  pose proof (stk_of_rw_cells usegs _ _ _ Hj) as S1. pose proof (stk_of_rw_cells usegs _ _ _ Hb) as S2.
  pose proof (stk_of_rw_cells usegs _ _ _ Hm) as S3. pose proof (stk_of_rw_cells usegs _ _ _ Hsv) as S4.
  cbn [cells_size csize Nat.add] in S1, S2, S3, S4.
  lazymatch type of S1 with stk _ _ _ ?h => replace h with (sp2 + 12) in S1 by lia end.
  lazymatch type of S2 with stk _ _ _ ?h => replace h with (sp2 + 16396) in S2 by lia end.
  lazymatch type of S3 with stk _ _ _ ?h => replace h with (sp2 + 16416) in S3 by lia end.
  lazymatch type of S4 with stk _ _ _ ?h => replace h with (sp2 + 16464) in S4 by lia end.
  pose proof (stk_merge usegs m _ _ _ S1 S2 ltac:(destruct S1 as (A & B & _); destruct S2 as (C & D & _); lia)) as S12.
  pose proof (stk_merge usegs m _ _ _ S12 S3 ltac:(destruct S12 as (A & B & _); destruct S3 as (C & D & _); lia)) as S13.
  exact (stk_merge usegs m _ _ _ S13 S4 ltac:(destruct S13 as (A & B & _); destruct S4 as (C & D & _); lia)).
Qed.

(** The return at 0x17050: a0 = 0, sp up by 14432, the five loads, sp up by 2032, ret. *)
Lemma top_ret : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> gframeW c si s mi m (wz sp0) FC_X0 ->
  top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  evt usegs (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 0 s)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x2ac)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (top_cells_stk _ _ _ _ _ _ _ _ Hcells Hbuf Hmode) as Hstk.
  destruct Hcells as (Hj & Hsv).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  replace (sp0 - 16464 + 16416) with (sp0 + -48) in Hsv by lia.
  do 4 zstep.
  replace (sp0 - 16464 + 14432) with (sp0 + -2032) by lia.
  do 8 zstep.
  replace (sp0 + -2032 + 2032) with sp0 by lia.
  replace (sp0 - 16464 + 16464) with sp0 in Hstk by lia.
  apply evt_done. unfold top_post, gz_post. exists O.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m O (wz sp0) (wz (sp0 - 16464)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; [reflexivity|]. split; assumption.
Qed.

(** perror(P) at 0x1704c (an fopen gave NULL with errno [e]; whatever is owned stays owned), then 0. *)
Lemma top_perror : forall (path : list Z) (P e : Z) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z)
    (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  zlen path < 32 -> ro_str P path -> ro_slack P path ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> errno_is m e ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs (mbind (mg_perror strerror path e) (fun _ => mret 0)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x2a8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros path P e c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hpl Hro Hsl Hsp Hroom HB Henv0 Henv Hofl Herr Hen Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  unfold implM. apply impl_from_evt.
  zstep. ileave.
  eapply implM_bind.
  { pose proof (HPE path P e s Hpl) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact Herr|]. split; [exact Hen|]. split; [exact Hro|].
      split; [exact Hsl| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x2ac)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x2ac)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  (* the world after perror *)
  assert (Hst : forall a, sp0 - 16464 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m O (wz (sp0 - 16464)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16464)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : top_cells m' (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hmode' : exists jm, rw_cells usegs m' (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* 0x17050, the model's 0 *)
  apply implM_ret.
  apply (top_ret c si s' mi m' sp0 lo O0 O); assumption.
Qed.

(** The read FILE's block and the tid cell are kept by a call that writes only [X] and keeps the client [c'] (the
    FILE's block among the client's blocks). *)
Lemma rf_after : forall O c s s' m m' sp X f,
  In (mf_ptr f, FILE_BLOCK) O -> 0 <= mf_addr f -> mf_addr f + FILE_BLOCK <= 2 ^ 64 ->
  gframeW (cl_add O c) s s' m m' sp X ->
  (forall a, mf_addr f <= a < mf_addr f + FILE_BLOCK -> outside X a) ->
  (forall a, RATP - 168 <= a < RATP - 164 -> outside X a) -> rf m f -> rf m' f.
Proof.
  intros O c s s' m m' sp X f Hin H0 H1 Hfr HX HT Hrf.
  apply (rf_agree m m' f Hrf).
  - apply (tid_agree_after _ _ _ m m' _ _ (gframeW_add _ _ _ _ _ _ _ _ Hfr)). exact HT.
  - apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [exact H0| exact H1|].
    intros a Ha. split; [apply (gkept_add O c _ (mf_ptr f) FILE_BLOCK a Hin); exact Ha| apply HX; exact Ha].
Qed.

(** error("failed fclose") at 0x16fc0 (the read FILE's fclose failed), then (j 0x17050) 0. *)
Lemma top_close_err : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs (mbind (mg_error (Some (str "failed fclose"))) (fun _ => mret 0)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x278)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  (* fprintf(stderr, "%s: %s\n", prog, "failed fclose") *)
  unfold implM. apply impl_from_evt.
  do 9 zstep. ileave.
  eapply implM_bind.
  { pose proof (HER (Some (str "failed fclose")) s) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      apply msg_fclose_atS; [exact Hmi| rewrite unsigned_lit by lia; unfold GLOBALS_TOP in *; lia].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Herr' & Hrk)).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x29c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x29c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 16464 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m O (wz (sp0 - 16464)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16464)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : top_cells m' (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hmode' : exists jm, rw_cells usegs m' (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* j 0x17050, the model's 0 *)
  apply implM_ret. zstep.
  apply (top_ret c si s' mi m' sp0 lo O0 O); assumption.
Qed.

(** fclose(f) at 0x16fb4 on the read FILE (whatever else is owned, [O], stays owned), the "failed fclose" line when it
    fails, then 0. *)
Lemma top_close : forall (f : mfile) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_wr f = false -> 3 <= mf_fd f < 2 ^ 31 -> rblock_range (mf_addr f) FILE_BLOCK ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (mf_blk f ++ O) (wz (sp0 - 16464)) tp lo -> rf m f -> ofl_cells m (mf_addr f) -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs (mbind (mg_fclose f) (fun r2 => mbind (if r2 =? 0 then mret tt else mg_error (Some (str "failed fclose")))
                                                    (fun _ => mret 0))) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 s0 (wz (mf_addr f)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x26c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros f c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hwr Hfd Hrb Hsp Hroom HB Henv0 Henv Hrf Hofl Herr Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  (* mv a0,s1; fclose(f) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HFCr f s Hwr Hfd) as HR. unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv.
    - split; [reflexivity|]. split; [exact Hrf|]. split; [exact Hrb|]. split; [exact Hofl| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s' ms' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Ha0 & Hr01 & Hofl' & Hrk)).
  subst ms' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x274)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x274)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 16464 <= a -> outside OFL_IV a)
    by (intros a Ha; unfold OFL_IV; cbn [outside]; unfold OFL_HEAD; split; [lia| exact I]).
  assert (Herr' : stderr_wfileE m').
  { apply (stderr_wfileE_agree m m' Herr). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV. cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (mf_blk f ++ O) (wz (sp0 - 16464)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16464)) OFL_IV FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : top_cells m' (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hmode' : exists jm, rw_cells usegs m' (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* beqz a0 to 0x17050, else the "failed fclose" line *)
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 r) by lia.
  destruct (Z.eqb_spec r 0) as [Hz|Hnz]; cbv_concl_beta_iota.
  - apply evt_done. ileave. apply implM_ret.
    apply (top_ret c si s' mi m' sp0 lo O0 O); assumption.
  - apply evt_done. ileave.
    apply (top_close_err c si s' mi m' sp0 lo O0 O); assumption.
Qed.

(** The input's bytes [d] at [Pd]: kept for the caller (above the entry sp, in a client block or static), outside
    what the top may change ([FC_X0]), and away from the free stack and the top's frame. *)
Definition top_data (c : gcl) (sp0 lo Pd : Z) (d : list Z) : Prop :=
  0 < Pd /\ Pd + zlen d < 2 ^ 63
  /\ forall a, Pd <= a < Pd + zlen d -> gkept c sp0 a /\ outside FC_X0 a /\ (a < lo \/ sp0 <= a).

Lemma gkept_le : forall c sp sp' a, sp' <= sp -> gkept c sp a -> gkept c sp' a.
Proof. intros c sp sp' a Hle [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H]. Qed.

(** The input's bytes survive a call at sp2 whose client footprint misses them. *)
Lemma top_data_after : forall O c s s' m m' sp0 sp2 lo X Pd d,
  top_data c sp0 lo Pd d -> gframeW (cl_add O c) s s' m m' (wz sp2) X -> 0 <= sp2 <= sp0 -> sp0 < 2 ^ 64 ->
  (forall a, (a < lo \/ sp0 <= a) -> outside FC_X0 a -> outside X a) ->
  bytes_at usegs m Pd (to_bytes d) -> bytes_at usegs m' Pd (to_bytes d).
Proof.
  intros O c s s' m m' sp0 sp2 lo X Pd d (H0 & H1 & HD) Hfr Hsp Hsp0 HX Hb.
  apply (bytes_at_agree usegs m m' Pd _ Hb). unfold to_bytes. rewrite length_map.
  apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia| unfold zlen in H1; lia|].
  intros a Ha. unfold zlen in HD. destruct (HD a ltac:(lia)) as (Hk & Ho & Hl). split.
  - apply MgU.MgH.MgEnvKit.gkept_add. rewrite unsigned_lit by lia. exact (gkept_le c sp0 sp2 a ltac:(lia) Hk).
  - apply HX; assumption.
Qed.

(** A slice of a byte run. *)
Lemma bytes_at_slice : forall m A (d : list Z) off n,
  bytes_at usegs m A (to_bytes d) -> 0 <= off -> 0 <= n -> off + n <= zlen d ->
  bytes_at usegs m (A + off) (to_bytes (firstn (Z.to_nat n) (skipn (Z.to_nat off) d))).
Proof.
  intros m A d off n H Ho Hn Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) d) in H. unfold to_bytes in H |- *. rewrite map_app in H.
  apply bytes_at_app in H as [_ H]. rewrite length_map, length_firstn in H.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length d))) with off in H by (unfold zlen in Hl; lia).
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) d)) in H. rewrite map_app in H.
  apply bytes_at_app in H as [H _]. exact H.
Qed.

(** buf after a fread of [bs]: one byte run again. *)
Lemma top_buf_one : forall m A (bs : list Z) jd,
  zlen bs <= 16384 ->
  rw_cells usegs m A [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd] ->
  exists jb, rw_cells usegs m A [CB (Z.to_nat 16384) jb].
Proof.
  intros m A bs jd Hl H. apply MgU.MgH.MgGzc.cb2_one in H.
  replace (length bs + (Z.to_nat 16384 - length bs))%nat with (Z.to_nat 16384) in H by (unfold zlen in Hl; lia).
  eexists. exact H.
Qed.

(** The read-back loop's model after a fread that returned [bs], fuel [fuel] left, then the close. *)
Definition top_loop_m (fuel : nat) (d : list Z) (f : mfile) (bs : list Z) (off : Z) : M GSt Z :=
  mbind (if zlen bs =? 0 then mret f
         else mbind (massert ((off + zlen bs <=? zlen d)
                              && zl_eqb bs (firstn (List.length bs) (skipn (Z.to_nat off) d))))
                    (fun _ => mg_check_loop fuel d f (off + zlen bs)))
    (fun g' => mbind (mg_fclose g') (fun r2 => mbind (if r2 =? 0 then mret tt else mg_error (Some (str "failed fclose")))
                                                     (fun _ => mret 0))).

(** The read-back loop at 0x16f5c: s2 = the count fread gave, s3 = the offset in [d] so far, s4 = ~data (UBSan's wrap
    check on data + off, set before the loop); bcmp against the input, __assert_fail on a mismatch (the model's
    [massert] is [munr] there), the next fread and ferror, or the close. *)
Lemma top_loop : forall (fuel : nat) (d : list Z) (Pd : Z) (f : mfile) (bs : list Z) (off : Z) (O : list (gptr * Z))
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32) (jd : list byte),
  mf_wr f = false -> 3 <= mf_fd f < 2 ^ 31 -> rblock_range (mf_addr f) FILE_BLOCK ->
  Forall (fun x => 0 <= x < 256) (mf_buf f) ->
  0 <= off <= zlen d -> zlen d <= MG_MAXSIZE -> zlen bs <= 16384 -> Forall (fun x => 0 <= x < 256) bs ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (mf_blk f ++ O) (wz (sp0 - 16464)) tp lo -> rf m f -> ofl_cells m (mf_addr f) -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  rw_cells usegs m (sp0 - 16464 + 12) [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd] ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs (top_loop_m fuel d f bs off) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) (wz (mf_addr f)) a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen bs))
             (wz off) (wz (Z.lxor Pd 18446744073709551615)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x214)%Z)) fc
        None m (seg_rom usegs)).
Proof.
  induction fuel as [|fuel IH];
    intros d Pd f bs off O c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc jd Hwr Hfd Hrb Hfb Hoff Hdl Hbl Hbb Hdat Hdb Hsp Hroom HB Henv0 Henv Hrf Hofl
      Herr Hfrm Hcells Hbuf Hmode Hfc;
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw);
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12);
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP);
  unfold GLOBALS_TOP in NGT; rewrite unsigned_lit in NLO, NB, N47 by lia;
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  all: pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  all: rewrite unsigned_lit in N470 by lia.
  all: unfold top_loop_m.
  all: destruct (Z.eqb_spec (zlen bs) 0) as [Hz|Hnz].
  (* zero bytes: beqz to the close *)
  1, 3: (unfold implM; apply impl_from_evt; zstep; zstep;
         rewrite (swrap32_small (zlen bs + 0)) by lia; replace (zlen bs + 0) with 0 by lia;
         first [if_lit | idtac]; apply evt_done; ileave; apply implM_retb;
         destruct (top_buf_one m _ bs jd Hbl Hbuf) as [jb Hb1];
         apply (top_close f c si s mi m sp0 lo O0 O); try assumption; exists jb; exact Hb1).
  (* no fuel left: the model is munr past the massert *)
  1: { cbv beta iota. apply implM_bind_assoc. unfold massert.
       destruct (_ && _); [apply implM_retb; cbn [mg_check_loop]|]; apply implM_munr_bind. }
  (* fuel left, a nonempty chunk *)
  cbv beta iota. apply implM_bind_assoc.
  destruct ((off + zlen bs <=? zlen d) && zl_eqb bs (firstn (length bs) (skipn (Z.to_nat off) d))) eqn:Hc.
  2: { unfold massert. apply implM_munr_bind. }
  unfold massert. apply implM_retb.
  apply andb_prop in Hc as [Hc1 Hc2]. apply Z.leb_le in Hc1. apply zl_eqb_eq in Hc2.
  (* sext.w a2,s2; beqz (not taken); sll; srl; add a0,s0,a0; add a1,sp,20; bcmp(data + off, buf, n) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  rewrite (swrap32_small (zlen bs + 0)) by lia. replace (zlen bs + 0) with (zlen bs) by lia.
  rewrite (bv_eqb_wz0 (zlen bs)) by lia. replace (zlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz).
  cbv_concl_beta_iota.
  zstep. zstep.
  replace (Z.land (Z.land off 18446744073709551615) 4294967295) with off.
  2: { change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
       rewrite !Z.land_ones by lia. rewrite !Z.mod_small by (unfold MG_MAXSIZE in Hdl; lia). reflexivity. }
  (* bltu s4,a0: UBSan's wrap check on data + off, never taken (a rewrite: s4 = ~data is not a literal) *)
  zstep.
  pose proof Hdat as (HP0' & HP1' & _).
  rewrite (ubchk_lxor_ltu Pd off) by (unfold MG_MAXSIZE in Hdl; unfold zlen in *; lia).
  change (if false then wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x338)%Z) else wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x228)%Z)) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x228)%Z)).
  do 3 zstep. ileave.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(apply in_or_app; left; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr f)) with (mf_addr f) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  destruct Hdat as (HP0 & HP1 & HPd).
  assert (Hsl : bytes_at usegs m (Pd + off) (to_bytes bs)).
  { pose proof (bytes_at_slice m Pd d off (zlen bs) Hdb ltac:(lia) ltac:(lia) Hc1) as H.
    unfold zlen in H at 1. rewrite Nat2Z.id in H. rewrite <- Hc2 in H. exact H. }
  assert (Hbufb : bytes_at usegs m (sp0 - 16464 + 12) (to_bytes bs)).
  { pose proof Hbuf as Hn.
    change [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd]
      with ([CB (length bs) (to_bytes bs)] ++ [CB (Z.to_nat 16384 - length bs) jd]) in Hn.
    apply MgU.P.F_fwritex.rw_cells_app in Hn as [Hn _]. apply rw_cells_bytes_at in Hn. cbn [cells_bytes cbytes] in Hn.
    rewrite app_nil_r in Hn. exact Hn. }
  apply (implM_insert tt).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HBC (Pd + off) (sp0 - 16464 + 12) (to_bytes bs) (to_bytes bs) s eq_refl) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact Hsl|]. split; [exact Hbufb|].
      unfold to_bytes. rewrite length_map. unfold zlen in *.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s1 ms1 [Hpost Hleaf].
  assert (Es : s = s1) by (unfold mret in Hleaf; cbn [tleaf] in Hleaf; congruence). subst s1.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & (k & Ek & Hk)).
  subst ms1.
  assert (Ek0 : k = 0) by (apply Hk; reflexivity). subst k b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x234)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x234)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv1. rewrite app_nil_l in Henv1.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  (* the world after bcmp *)
  assert (Hrf1 : rf m1 f).
  { apply (rf_after (mf_blk f ++ O) c s s m m1 (wz (sp0 - 16464)) [] f); try assumption;
      [apply in_or_app; left; left; reflexivity| lia| unfold FILE_BLOCK; lia| intros; exact I| intros; exact I]. }
  assert (Hsta : ofl_cells m1 (mf_addr f) /\ stderr_wfileE m1).
  { apply (statics_afterE _ _ _ m m1 _ _ _ Hfr1); try assumption; intros; exact I. }
  destruct Hsta as [Hofl1 Herr1].
  assert (Hfr0 : gframeW c s s m m1 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (mf_blk f ++ O) (wz (sp0 - 16464)) tp lo s s m m1 (wz sp0) (wz (sp0 - 16464)) [] FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm1.
  assert (Hcells1 : top_cells m1 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct (top_buf_one m _ bs jd Hbl Hbuf) as [jb Hb]. exists jb.
    apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hmode1 : exists jm, rw_cells usegs m1 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm.
    apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hdb1 : bytes_at usegs m1 Pd (to_bytes d)).
  { apply (top_data_after (mf_blk f ++ O) c s s m m1 sp0 (sp0 - 16464) lo [] Pd d); try assumption;
      [split; [exact HP0| split; [exact HP1| exact HPd]]| lia| lia| intros; exact I]. }
  (* bnez a0 (0: equal); add s3,s3,s2; add a0,sp,20; li a1,1; lui a2,4; mv a3,s1; fread(buf, 1, 16384, f) *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac].
  do 6 zstep. ileave.
  cbn [mg_check_loop]. apply implM_bind_assoc.
  eapply implM_bind.
  { pose proof (HFR f (sp0 - 16464 + 12) MG_BUFLEN s Hfd Hwr ltac:(unfold MG_BUFLEN; lia)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv1.
    - split; [reflexivity|]. split; [exact Hrf1|]. split; [exact Hfb|].
      split; [unfold MG_BUFLEN; exact Hbuf1|]. split; [rewrite unsigned_lit by lia; lia|].
      split; [unfold MG_BUFLEN; lia|]. split; [unfold MG_BUFLEN; first [lia | (unfold cl_add; cbn [cl_B]; lia)]|].
      split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros [bs' f'] s2 ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2
                     & m2 & Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & (Ha0 & Hlen & Hbuf2 & Ep & Efd & Ewr & Hrf2 & Hrk & Hbs2
                     & Hfb2)).
  subst ms2 e0. cbn [fst snd] in *.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x250)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x250)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv2.
  replace (mf_blk f) with (mf_blk f') in Henv2 by (unfold mf_blk; rewrite Ep; reflexivity).
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr2) as Hfr21.
  assert (Ea : mf_addr f' = mf_addr f) by (unfold mf_addr; rewrite Ep; reflexivity).
  (* the world after fread *)
  assert (HXb : forall a, (a < sp0 - 16464 + 12 \/ sp0 - 16464 + 12 + MG_BUFLEN <= a) ->
                outside [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m2 (mf_addr f) /\ stderr_wfileE m2).
  { apply (statics_afterE _ _ _ m1 m2 _ _ _ Hfr21); try assumption; intros a Ha; apply HXb; unfold OFL_LOCK, MG_BUFLEN in *;
      lia. }
  destruct Hsta as [Hofl2 Herr2]. rewrite <- Ea in Hofl2.
  assert (Hfr0' : gframeW c s s2 m1 m2 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m1 (mf_blk f ++ O) (wz (sp0 - 16464)) tp lo s s2 m1 m2 (wz sp0) (wz (sp0 - 16464))
             [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] FC_X0); [exact Henv1 | exact Hfr21 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. apply HXb. unfold MG_BUFLEN. lia. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm1 Hfr0') as Hfrm2.
  assert (Hcells2 : top_cells m2 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells1 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr21 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. lia.
    - apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr21 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. unfold MG_BUFLEN. lia. }
  assert (Hmode2 : exists jm, rw_cells usegs m2 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode1 as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr21 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. unfold MG_BUFLEN. lia. }
  assert (Hdb2 : bytes_at usegs m2 Pd (to_bytes d)).
  { apply (top_data_after O c s s2 m1 m2 sp0 (sp0 - 16464) lo [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] Pd d);
      try assumption; [split; [exact HP0| split; [exact HP1| exact HPd]]| lia| lia|].
    intros a Ha _. apply HXb. unfold MG_BUFLEN. lia. }
  destruct Hbuf2 as [jd2 Hbuf2]. unfold MG_BUFLEN in Hlen, Hbuf2.
  (* mv s2,a0; mv a0,s1; ferror(f): 0, no model step *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  apply (implM_insert 0).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HFE f') as HR. unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv2.
    - split; [exact Hrf2| rewrite Ea; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc2. }
  intros r3' s3 ms3 [Hpost Hleaf3].
  unfold mret in Hleaf3. cbn [tleaf] in Hleaf3. injection Hleaf3 as Er Es. subst r3' s3.
  destruct Hpost as (w0 & w1 & w2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & w3 & w4 & w5 & w6 & F3 & fc3
                     & m3 & Ems & Hfc3 & Henv3 & Hfr3 & Hkp3 & (Ha0' & Hrf3)).
  subst ms3 g0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x25c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x25c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv3.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr3) as Hfr31.
  assert (Hsta : ofl_cells m3 (mf_addr f') /\ stderr_wfileE m3).
  { apply (statics_afterE _ _ _ m2 m3 _ _ _ Hfr31); try assumption; intros; exact I. }
  destruct Hsta as [Hofl3 Herr3].
  assert (Hfr0'' : gframeW c s2 s2 m2 m3 (wz sp0) FC_X0).
  { apply (gframeW_upE c s2 m2 (mf_blk f' ++ O) (wz (sp0 - 16464)) tp lo s2 s2 m2 m3 (wz sp0) (wz (sp0 - 16464)) [] FC_X0);
      [exact Henv2 | exact Hfr31 | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm2 Hfr0'') as Hfrm3.
  assert (Hcells3 : top_cells m3 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells2 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hmode3 : exists jm, rw_cells usegs m3 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode2 as [jm Hb]. exists jm.
    apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf3 : rw_cells usegs m3 (sp0 - 16464 + 12)
                    [CB (length bs') (to_bytes bs'); CB (Z.to_nat 16384 - length bs') jd2]).
  { apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hbuf2); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hdb3 : bytes_at usegs m3 Pd (to_bytes d)).
  { apply (top_data_after O c s2 s2 m2 m3 sp0 (sp0 - 16464) lo [] Pd d); try assumption;
      [split; [exact HP0| split; [exact HP1| exact HPd]]| lia| lia| intros; exact I]. }
  (* beqz a0 (0) back to 0x16f5c *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac].
  apply evt_done. ileave.
  rewrite <- Ea.
  eapply (IH d Pd f' bs' (off + zlen bs) O c si s2 mi m3 sp0 lo O0); try eassumption.
  - rewrite Ewr. exact Hwr.
  - rewrite Efd. exact Hfd.
  - rewrite Ea. exact Hrb.
  - lia.
  - split; [exact HP0| split; [exact HP1| exact HPd]].
Qed.

(** The read-back at 0x16f04: fopen(IN_NAME, "rb") (perror(IN_NAME) and 0 on NULL), memset(buf, 0, 16384), the first
    fread and ferror, s3 = 0, then the loop ([top_loop]); whatever else is owned, [O], stays owned. *)
Lemma top_rb : forall (fuel : nat) (d : list Z) (Pd : Z) (O : list (gptr * Z))
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  zlen d <= MG_MAXSIZE -> top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs
    (mbind (mg_fopen_at IN_NAME false)
       (fun o2 => match o2 with
                  | inr e => mbind (mg_perror strerror IN_NAME e) (fun _ => mret 0)
                  | inl g => mbind (mg_check_loop (S fuel) d g 0)
                               (fun g' => mbind (mg_fclose g')
                                            (fun r2 => mbind (if r2 =? 0 then mret tt
                                                              else mg_error (Some (str "failed fclose")))
                                                         (fun _ => mret 0)))
                  end)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1bc)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel d Pd O c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  pose proof Hdat as (HP0 & HP1 & HPd).
  (* fopen(IN_NAME, "rb") *)
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  unfold mg_fopen_at.
  eapply implM_bind.
  { pose proof (HFOr IN_NAME STR_IN s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR. eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact ro_str_in|]. split; [exact ro_slack_in|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Hofl| exact Htid].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros o s1' ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & HR').
  subst ms1.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1d0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1d0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv1. cbv beta iota in Henv1.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  (* the world after fopen *)
  assert (Hst1 : forall a, lo <= a -> outside (OFL_IV ++ ERRNO_IV) a)
    by (intros a Ha; unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO; cbn [outside app]; repeat split; lia).
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m m1 Herr). apply (agree_gframeW _ _ _ m m1 _ _ _ _ Hfr1); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app].
    repeat split; lia. }
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m m1 Htid). apply (tid_agree_after _ _ _ m m1 _ _ Hfr1). intros a Ha.
    unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RATP in *. cbn [outside app]. repeat split; lia. }
  assert (Hfr0 : gframeW c s s1' m m1 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m O (wz (sp0 - 16464)) tp lo s s1' m m1 (wz sp0) (wz (sp0 - 16464))
             (OFL_IV ++ ERRNO_IV) FC_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm1.
  assert (Hcells1 : top_cells m1 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst1. lia.
    - apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst1. lia. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst1. lia. }
  assert (Hmode1 : exists jm, rw_cells usegs m1 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst1. lia. }
  assert (Hdb1 : bytes_at usegs m1 Pd (to_bytes d)).
  { apply (top_data_after O c s s1' m m1 sp0 (sp0 - 16464) lo (OFL_IV ++ ERRNO_IV) Pd d); try assumption; [lia| lia|].
    intros a _ Ho. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  destruct o as [g|e].
  2: { (* NULL: beqz a0 to the block that sets a0 = IN_NAME, then j to the shared perror call *)
    destruct HR' as (Ha0 & Hen & Hofl1). subst b0.
    rewrite app_nil_l in Henv1.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. zstep. zstep. zstep. ileave. cbv_concl_beta_iota.
    eapply (top_perror IN_NAME STR_IN e c si s1' mi m1 sp0 lo O0 O); try eassumption.
    - vm_compute. reflexivity.
    - exact ro_str_in.
    - exact ro_slack_in. }
  (* a read FILE: memset(buf, 0, 16384) *)
  destruct HR' as (Ha0 & Hrf1 & Hwr & Hmb & Hfd & Hrb & Hofl1). subst b0.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr g) FILE_BLOCK Henv1 ltac:(apply in_or_app; left; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr g)) with (mf_addr g) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 (mf_addr g)) by lia.
  replace (mf_addr g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota.
  do 5 zstep.
  destruct Hbuf1 as [jb Hb].
  eapply evt_cut; [eapply MgU.P.F_memset.memset_callZ; [exact Hb | exact Hmi1 | lia | lia | lia | lia] |].
  intros msm (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m2 & -> & MUM & WMM & MIM & FZ).
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1e8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1e8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hcl : gclientW c s1' (wz (sp0 - 16464)) (sp0 - 16464 + 12) 16384).
  { split; [left; rewrite unsigned_lit by lia; lia|]. unfold loc_away, LOCALE_CELL, RATP. lia. }
  destruct (Lcw c s1' m1 m2 (mf_blk g ++ O) (wz (sp0 - 16464)) tp lo (sp0 - 16464 + 12) 16384 Henv1 Hcl MUM WMM MIM)
    as [Henv2 Hfr2].
  assert (Hout2 : forall a, (a < sp0 - 16464 + 12 \/ sp0 - 16464 + 12 + 16384 <= a) ->
                  outside [(sp0 - 16464 + 12, sp0 - 16464 + 12 + 16384)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hrf2 : rf m2 g).
  { apply (rf_agree m1 m2 g Hrf1).
    - apply (tid_agree_munch _ m1 m2 MUM). intros a Ha. apply Hout2. unfold RATP in *. lia.
    - apply (agree_of_munch _ _ _ _ _ MUM). intros a Ha. apply Hout2. unfold FILE_BLOCK in Ha. lia. }
  assert (Hofl2 : ofl_cells m2 (mf_addr g)).
  { apply (ofl_cells_agree m1 m2 _ Hofl1). apply (agree_of_munch _ _ _ _ _ MUM). intros a Ha. apply Hout2.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr2 : stderr_wfileE m2).
  { apply (stderr_wfileE_agree m1 m2 Herr1). apply (agree_of_munch _ _ _ _ _ MUM). intros a Ha. apply Hout2. lia. }
  assert (Hfr0' : gframeW c s1' s1' m1 m2 (wz sp0) FC_X0).
  { apply (gframeW_upE c s1' m1 (mf_blk g ++ O) (wz (sp0 - 16464)) tp lo s1' s1' m1 m2 (wz sp0) (wz (sp0 - 16464))
             [(sp0 - 16464 + 12, sp0 - 16464 + 12 + 16384)] FC_X0); [exact Henv1 | exact Hfr2 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. apply Hout2. lia. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm1 Hfr0') as Hfrm2.
  assert (Hcells2 : top_cells m2 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells1 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_transport usegs _ m1 m2 _ _ Hj MUM WMM).
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    - apply (rw_cells_transport usegs _ m1 m2 _ _ Hsv MUM WMM).
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (Hmode2 : exists jm, rw_cells usegs m2 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode1 as [jm H]. exists jm. apply (rw_cells_transport usegs _ m1 m2 _ _ H MUM WMM).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (Hdb2 : bytes_at usegs m2 Pd (to_bytes d)).
  { apply (bytes_at_agree usegs m1 m2 Pd _ Hdb1). apply (agree_of_munch _ _ _ _ _ MUM). intros a Ha. apply Hout2.
    unfold to_bytes in Ha. rewrite length_map in Ha. unfold zlen in HPd. destruct (HPd a ltac:(lia)) as (_ & _ & Hl).
    lia. }
  (* add a0,sp,20; li a1,1; lui a2,4; mv a3,s1; fread(buf, 1, 16384, f) *)
  do 5 zstep. ileave.
  cbn [mg_check_loop]. apply implM_bind_assoc.
  eapply implM_bind.
  { pose proof (HFR g (sp0 - 16464 + 12) MG_BUFLEN s1' Hfd Hwr ltac:(unfold MG_BUFLEN; lia)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv2.
    - split; [reflexivity|]. split; [exact Hrf2|]. split; [rewrite Hmb; constructor|].
      split; [unfold MG_BUFLEN; eexists; exact FZ|]. split; [rewrite unsigned_lit by lia; lia|].
      split; [unfold MG_BUFLEN; lia|]. split; [unfold MG_BUFLEN; first [lia | (unfold cl_add; cbn [cl_B]; lia)]|].
      split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - assumption. }
  intros [bs g'] s2' ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2
                     & m3 & Ems & Hfc2 & Henv3 & Hfr3 & Hkp3 & (Ha0' & Hlen & Hbuf3 & Ep & Efd & Ewr & Hrf3 & Hrk & Hbs3
                     & Hfb3)).
  subst ms2 e0. cbn [fst snd] in *.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1fc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1fc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv3.
  replace (mf_blk g) with (mf_blk g') in Henv3 by (unfold mf_blk; rewrite Ep; reflexivity).
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr3) as Hfr31.
  assert (Ea : mf_addr g' = mf_addr g) by (unfold mf_addr; rewrite Ep; reflexivity).
  (* the world after fread *)
  assert (HXb : forall a, (a < sp0 - 16464 + 12 \/ sp0 - 16464 + 12 + MG_BUFLEN <= a) ->
                outside [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m3 (mf_addr g) /\ stderr_wfileE m3).
  { apply (statics_afterE _ _ _ m2 m3 _ _ _ Hfr31); try assumption; intros a Ha; apply HXb; unfold OFL_LOCK, MG_BUFLEN in *;
      lia. }
  destruct Hsta as [Hofl3 Herr3]. rewrite <- Ea in Hofl3.
  assert (Hfr0'' : gframeW c s1' s2' m2 m3 (wz sp0) FC_X0).
  { apply (gframeW_upE c s1' m2 (mf_blk g ++ O) (wz (sp0 - 16464)) tp lo s1' s2' m2 m3 (wz sp0) (wz (sp0 - 16464))
             [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] FC_X0); [exact Henv2 | exact Hfr31 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. apply HXb. unfold MG_BUFLEN. lia. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm2 Hfr0'') as Hfrm3.
  assert (Hcells3 : top_cells m3 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells2 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. lia.
    - apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. unfold MG_BUFLEN. lia. }
  assert (Hmode3 : exists jm, rw_cells usegs m3 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode2 as [jm Hb3]. exists jm. apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr31 Hb3); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply HXb. unfold MG_BUFLEN. lia. }
  assert (Hdb3 : bytes_at usegs m3 Pd (to_bytes d)).
  { apply (top_data_after O c s1' s2' m2 m3 sp0 (sp0 - 16464) lo [(sp0 - 16464 + 12, sp0 - 16464 + 12 + MG_BUFLEN)] Pd d);
      try assumption; [lia| lia|].
    intros a Ha _. apply HXb. unfold MG_BUFLEN. lia. }
  destruct Hbuf3 as [jd3 Hbuf3]. unfold MG_BUFLEN in Hlen, Hbuf3.
  (* mv s2,a0; mv a0,s1; ferror(f): 0, no model step *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  apply (implM_insert 0).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HFE g') as HR. unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv3.
    - split; [exact Hrf3| rewrite Ea; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc2. }
  intros r4' s4' ms4 [Hpost Hleaf4].
  unfold mret in Hleaf4. cbn [tleaf] in Hleaf4. injection Hleaf4 as Er Es. subst r4' s4'.
  destruct Hpost as (w0 & w1 & w2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & w3 & w4 & w5 & w6 & F4 & fc4
                     & m4 & Ems & Hfc4 & Henv4 & Hfr4 & Hkp4 & (Ha0'' & Hrf4)).
  subst ms4 h0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x208)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x208)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv4.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr4) as Hfr41.
  assert (Hsta : ofl_cells m4 (mf_addr g') /\ stderr_wfileE m4).
  { apply (statics_afterE _ _ _ m3 m4 _ _ _ Hfr41); try assumption; intros; exact I. }
  destruct Hsta as [Hofl4 Herr4].
  assert (Hfr0''' : gframeW c s2' s2' m3 m4 (wz sp0) FC_X0).
  { apply (gframeW_upE c s2' m3 (mf_blk g' ++ O) (wz (sp0 - 16464)) tp lo s2' s2' m3 m4 (wz sp0) (wz (sp0 - 16464)) []
             FC_X0); [exact Henv3 | exact Hfr41 | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm3 Hfr0''') as Hfrm4.
  assert (Hcells4 : top_cells m4 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells3 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr41 Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr41 Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hmode4 : exists jm, rw_cells usegs m4 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode3 as [jm Hb4]. exists jm.
    apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr41 Hb4); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf4 : rw_cells usegs m4 (sp0 - 16464 + 12)
                    [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd3]).
  { apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr41 Hbuf3); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hdb4 : bytes_at usegs m4 Pd (to_bytes d)).
  { apply (top_data_after O c s2' s2' m3 m4 sp0 (sp0 - 16464) lo [] Pd d); try assumption; [lia| lia| intros; exact I]. }
  (* bnez a0 (0) not taken; li s3,0; not s4,s0 (UBSan: ~data for the loop's wrap check); the loop *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac]. zstep. zstep.
  replace (Z.land Pd 18446744073709551615) with Pd.
  2: { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
       rewrite Z.mod_small by (unfold zlen in *; lia). reflexivity. }
  apply evt_done. ileave.
  rewrite <- Ea.
  eapply (top_loop fuel d Pd g' bs 0 O c si s2' mi m4 sp0 lo O0); try eassumption.
  - rewrite Ewr. exact Hwr.
  - rewrite Efd. exact Hfd.
  - rewrite Ea. exact Hrb.
  - unfold zlen in Hdl |- *. lia.
Qed.

(** The read-back's model at fuel [fuel] (the check loop's fuel is [S fuel]). *)
Definition top_rb_m (fuel : nat) (d : list Z) : M GSt Z :=
  mbind (mg_fopen_at IN_NAME false)
    (fun o2 => match o2 with
               | inr e => mbind (mg_perror strerror IN_NAME e) (fun _ => mret 0)
               | inl g => mbind (mg_check_loop (S fuel) d g 0)
                            (fun g' => mbind (mg_fclose g')
                                         (fun r2 => mbind (if r2 =? 0 then mret tt
                                                           else mg_error (Some (str "failed fclose")))
                                                      (fun _ => mret 0)))
               end).

(** The tid cell and the top's frame are outside what file_compress / file_uncompress may change. *)
Lemma tid_out_fcx0 : forall a, RATP - 168 <= a < RATP - 164 -> outside FC_X0 a.
Proof.
  intros a Ha. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RATP in *. cbn [outside app].
  repeat split; lia.
Qed.

Lemma fcx0_above : forall a, (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a -> outside FC_X0 a.
Proof.
  intros a Ha. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO in *. cbn [outside app].
  repeat split; lia.
Qed.

(** The input's bytes survive a call at sp2 that frames the client [c] itself. *)
Lemma top_data_after0 : forall c s s' m m' sp0 sp2 lo X Pd d,
  top_data c sp0 lo Pd d -> gframeW c s s' m m' (wz sp2) X -> 0 <= sp2 <= sp0 -> sp0 < 2 ^ 64 ->
  (forall a, (a < lo \/ sp0 <= a) -> outside FC_X0 a -> outside X a) ->
  bytes_at usegs m Pd (to_bytes d) -> bytes_at usegs m' Pd (to_bytes d).
Proof.
  intros c s s' m m' sp0 sp2 lo X Pd d (H0 & H1 & HD) Hfr Hsp Hsp0 HX Hb.
  apply (bytes_at_agree usegs m m' Pd _ Hb). unfold to_bytes. rewrite length_map.
  apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia| unfold zlen in H1; lia|].
  intros a Ha. unfold zlen in HD. destruct (HD a ltac:(lia)) as (Hk & Ho & Hl). split.
  - rewrite unsigned_lit by lia. exact (gkept_le c sp0 sp2 a ltac:(lia) Hk).
  - apply HX; assumption.
Qed.

(** The top's world after file_compress / file_uncompress (a call at sp2 = sp0 - 16464 framed by [FC_X0]). *)
Lemma top_after_x0 : forall (c : gcl) (si s s' : GSt) (mi m m' : mem) (sp0 lo : Z) (O : list (gptr * Z)) (tp : word)
    (Pd : Z) (d : list Z) (r4 r3 r2 r1 r0 rr : word),
  genvW c s m O (wz (sp0 - 16464)) tp lo -> gframeW c s s' m m' (wz (sp0 - 16464)) FC_X0 ->
  0 <= sp0 - 16464 -> sp0 <= 2 ^ 47 ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) -> tid_cell m ->
  top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) ->
  gframeW c si s' mi m' (wz sp0) FC_X0 /\ bytes_at usegs m' Pd (to_bytes d) /\ tid_cell m'
  /\ top_cells m' (sp0 - 16464) r4 r3 r2 r1 r0 rr
  /\ (exists jb, rw_cells usegs m' (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb])
  /\ (exists jm, rw_cells usegs m' (sp0 - 16464 + 16396) [CB 20 jm]).
Proof.
  intros c si s s' mi m m' sp0 lo O tp Pd d r4 r3 r2 r1 r0 rr Henv Hfr Hs0 Hs1 Hfrm Hdat Hdb Htid Hcells Hbuf Hmode.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO by lia.
  assert (HX : forall a, sp0 - 16464 <= a -> outside FC_X0 a) by (intros a Ha; apply fcx0_above; lia).
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m O (wz (sp0 - 16464)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16464)) FC_X0 FC_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia | intros x Hx _; exact Hx]. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0)|].
  split.
  { apply (top_data_after0 c s s' m m' sp0 (sp0 - 16464) lo FC_X0 Pd d Hdat Hfr); [lia | lia | | exact Hdb].
    intros a _ Ho; exact Ho. }
  split.
  { apply (tid_cell_agree m m' Htid). apply (tid_agree_after _ _ _ m m' _ _ Hfr). exact tid_out_fcx0. }
  split.
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply HX. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply HX. lia. }
  split.
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply HX. lia. }
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply HX. lia. }
Qed.

(** file_compress(IN_NAME, mode) at 0x16edc (MgFc), file_uncompress(OUT_NAME) (MgFu) when it gave 0, then the
    read-back ([top_rb]); the mode string at sp2 + 16396. *)
Lemma top_fcu : forall (fuel : nat) (d : list Z) (Pd : Z) (mode : list Z)
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  zlen d <= MG_MAXSIZE -> 49152 * Z.of_nat (S fuel) <= POS_MAX ->
  GzContracts.cstr usegs m (sp0 - 16464 + 16396) mode -> zlen mode < 16 ->
  (exists pm, parse_mode mode mode0 = Some pm /\ (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm) = GZ_WRITE) ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs
    (mbind (mg_file_compress gops gfuel strerror (S fuel) mode)
       (fun rc => if rc =? 0 then mbind (mg_file_uncompress gops gfuel strerror (S fuel))
                                    (fun ru => if ru =? 0 then top_rb_m fuel d else mret 0)
                  else mret 0)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x190)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel d Pd mode c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hfuel Hcstr Hml Hpm Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm
    Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  (* auipc a0; add a0 (IN_NAME); lui a1,4; addw a1,a1,20; add a1,sp,a1; file_compress(IN_NAME, mode) *)
  unfold implM. apply impl_from_evt.
  do 6 zstep. ileave.
  eapply implM_bind.
  { eapply (fc_ok br_strlenW_u grM_gzopen_u grW_zrd_keep_law grW_zri_keep_law grE_zrdE_keep
              gwE_gzwrite_u gwE_gzclose_wr_u grE_gzerror2_u gwE_gzerror2_u vsnprintf gfuel strerror rf errno_is stk_fprintf stk_fread stk_ferror stk_fclose_r stk_snprintf
              stk_fopen stk_perror stk_unlink HER HFR HFE HFCr rf_agree HSNss HFOr HPE HCG HUL HMSw (S fuel) mode
              (sp0 - 16464 + 16396)).
    all: try (rewrite unsigned_lit by lia).
    - exact Henv.
    - exact Hr10.
    - replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc.
    - exact Hofl.
    - exact Herr.
    - exact Htid.
    - exact Hcstr.
    - lia.
    - lia.
    - lia.
    - exact Hpm.
    - lia.
    - apply bv_eq. vm_compute. reflexivity.
    - reflexivity. }
  intros rc s1' ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & (Ha0' & Hrc & Hofl1 & Herr1)).
  subst ms1 b0. cbv beta in Henv1.
  rewrite (unsigned_lit (sp0 - 16464)) in Henv1, Hfr |- * by lia.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1a8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1a8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  destruct (top_after_x0 c si s s1' mi m m1 sp0 lo [] tp Pd d r4 r3 r2 r1 r0 rr Henv Hfr ltac:(lia) ltac:(lia)
              Hfrm Hdat Hdb Htid Hcells Hbuf Hmode) as (Hfrm1 & Hdb1 & Htid1 & Hcells1 & Hbuf1 & Hmode1).
  destruct Hrc as [-> | ->].
  - (* 0: bnez not taken; auipc, add a0 = OUT_NAME; file_uncompress *)
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. do 3 zstep. ileave.
    cbv_concl_beta_iota. change (0 =? 0) with true. cbv_concl_beta_iota.
    eapply implM_bind.
    { eapply (fu_ok br_strlenW_u grW_zrd_keep_law grW_zri_keep_law grM_gzclose_rd grM_gzread
                grM_gzerror2 vsnprintf gfuel strerror errno_is stk_fprintf stk_snprintf stk_strcmp stk_fopen stk_perror
                stk_unlink HER HFW HFC HSN HSC HFOw HPE HCG HUL (HGO_u vsnprintf) HMSr (S fuel)).
      all: try (rewrite unsigned_lit by lia).
      - exact Henv1.
      - exact Hr11.
      - replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc1.
      - exact Hofl1.
      - exact Herr1.
      - exact Htid1.
      - exact Hfuel.
      - apply bv_eq. vm_compute. reflexivity. }
    intros ru s2' ms2 Hpost.
    destruct Hpost as (O2 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2
                       & m2 & Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & (Ha0u & Hofl2 & Herr2 & Hru)).
    subst ms2 e0. cbv beta in Henv2.
    rewrite (unsigned_lit (sp0 - 16464)) in Henv2, Hfr2 |- * by lia.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1b8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x1b8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    destruct (top_after_x0 c si s1' s2' mi m1 m2 sp0 lo [] tp Pd d r4 r3 r2 r1 r0 rr Henv1 Hfr2 ltac:(lia) ltac:(lia)
                Hfrm1 Hdat Hdb1 Htid1 Hcells1 Hbuf1 Hmode1) as (Hfrm2 & Hdb2 & Htid2 & Hcells2 & Hbuf2 & Hmode2).
    destruct Hru as [-> | ->].
    + (* 0: bnez not taken; the read-back *)
      unfold implM. apply impl_from_evt.
      zstep. first [if_lit | idtac]. ileave.
      cbv_concl_beta_iota. change (0 =? 0) with true. cbv_concl_beta_iota. unfold top_rb_m.
      eapply (top_rb fuel d Pd O2 c si s2' mi m2 sp0 lo O0);
        [exact Hdl | exact Hdat | exact Hdb2 | exact Hsp | exact Hroom | exact HB | exact Henv0 | exact Henv2
        | exact Hofl2 | exact Herr2 | exact Htid2 | exact Hfrm2 | exact Hcells2 | exact Hbuf2 | exact Hmode2 | exact Hfc2].
    + (* -1: bnez to the return of 0 *)
      unfold implM. apply impl_from_evt.
      zstep. first [if_lit | idtac]. ileave.
      cbv_concl_beta_iota. change (-1 =? 0) with false. cbv_concl_beta_iota.
      apply implM_ret.
      apply (top_ret c si s2' mi m2 sp0 lo O0 O2);
        [exact Hroom | exact HB | exact Henv0 | exact Henv2 | exact Hofl2 | exact Herr2 | exact Hfrm2 | exact Hcells2
        | exact Hbuf2 | exact Hmode2 | exact Hfc2].
  - (* -1: bnez to the return of 0 *)
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave.
    cbv_concl_beta_iota. change (-1 =? 0) with false. cbv_concl_beta_iota.
    apply implM_ret.
    apply (top_ret c si s1' mi m1 sp0 lo O0 []);
      [exact Hroom | exact HB | exact Henv0 | exact Henv1 | exact Hofl1 | exact Herr1 | exact Hfrm1 | exact Hcells1
      | exact Hbuf1 | exact Hmode1 | exact Hfc1].
Qed.

Lemma unsigned8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. simpl. lia. Qed.

(** The harness's digit: d[0] - (d[0] * 205 >> 11) * 10 is d[0] % 10 below 256, or'd with '0'. *)
Lemma digit_ok : forall x, 0 <= x < 256 ->
  Z.lor (Z.land (bv_swrap 32 (x - Z.land (Z.shiftr (Z.land (x * 205) 18446744073709551615) 11 * 10)
                                        18446744073709551615)) 18446744073709551615) 48 = 48 + x mod 10.
Proof.
  intros x Hx.
  assert (H : forallb (fun k : nat => let y := Z.of_nat k in
     Z.eqb (Z.lor (Z.land (bv_swrap 32 (y - Z.land (Z.shiftr (Z.land (y * 205) 18446744073709551615) 11 * 10)
                                                  18446744073709551615)) 18446744073709551615) 48) (48 + y mod 10))
     (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat x) ltac:(apply in_seq; lia)). cbv zeta in H.
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.

(** The output mode the harness builds from the first input byte (the release harness): gzopen parses it as a
    write. *)
Lemma outmode_cases : forall d0, exists a b, 0 <= a < 10 /\ 0 <= b < 4 /\
  mg_outmode d0 = [119; 98] ++
                  (if a =? 0 then [] else [a] ++ (match b with 1 => [102] | 2 => [104] | 3 => [82] | _ => [] end)).
Proof.
  intros d0. exists (d0 mod 10), (d0 mod 4). split; [apply Z.mod_pos_bound; lia|].
  split; [apply Z.mod_pos_bound; lia|].
  reflexivity.
Qed.

Lemma outmode_ok : forall d0,
  (exists pm, parse_mode (mg_outmode d0) mode0 = Some pm
              /\ (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm) = GZ_WRITE)
  /\ Forall (fun x => 0 < x < 256) (mg_outmode d0) /\ zlen (mg_outmode d0) < 16.
Proof.
  intros d0. destruct (outmode_cases d0) as (a & b & Ha & Hb & ->).
  assert (Ea : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7 \/ a = 8 \/ a = 9) by lia.
  assert (Eb : b = 0 \/ b = 1 \/ b = 2 \/ b = 3) by lia.
  destruct Ea as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    destruct Eb as [->|[->|[->| ->]]];
    (split; [eexists; split; reflexivity| split; [repeat constructor; lia| vm_compute; reflexivity]]).
Qed.

(** Byte lists equal by their values (a computed byte's proof may carry its pre-wrap value). *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1| apply IH; exact H2].
Qed.

Lemma le1_small8 : forall v, 0 <= v < 256 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.

(** sb of a word that is not a byte. *)
Lemma le1_lit64 : forall v, 0 <= v < 2 ^ 64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.

(** 0004: a fact about the first input byte, proved by computing it at all 256 values (the mode block's divide by
    10 and mod 5). *)
Lemma z256_eqz (f g : Z -> Z) :
  forallb (fun k : nat => Z.eqb (f (Z.of_nat k)) (g (Z.of_nat k))) (seq 0 256) = true ->
  forall x, 0 <= x < 256 -> f x = g x.
Proof.
  intros H x Hx. rewrite forallb_forall in H.
  specialize (H (Z.to_nat x) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
  apply Z.eqb_eq in H. exact H.
Qed.

Ltac z256_tac d0 :=
  lazymatch goal with
  | |- ?L = ?R =>
    let f := eval pattern d0 in L in
    let g := eval pattern d0 in R in
    lazymatch f with
    | ?F _ => lazymatch g with ?G _ => apply (z256_eqz F G); [vm_compute; reflexivity | lia] end
    end
  end.

(** The mode area as the stores left it: one client write of the 20 bytes since [m]; the mode string is a C string
    there and the area is again 20 free bytes; then [top_fcu]. *)
Lemma top_mode_fin : forall (fuel : nat) (d0 : Z) (dr : list Z) (Pd : Z) (cs : list cell)
    (c : gcl) (si s : GSt) (mi m m3 : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  zlen (d0 :: dr) <= MG_MAXSIZE -> 49152 * Z.of_nat (S fuel) <= POS_MAX ->
  top_data c sp0 lo Pd (d0 :: dr) -> bytes_at usegs m Pd (to_bytes (d0 :: dr)) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) -> frm0 fc ->
  munch [(sp0 - 16464 + 16396, sp0 - 16464 + 16396 + 20)] m m3 -> wmono usegs m m3 -> mem_inv usegs m3 ->
  rw_cells usegs m3 (sp0 - 16464 + 16396) cs -> cells_size cs = 20%nat ->
  firstn (length (mg_outmode d0 ++ [0])) (cells_bytes cs) = gz_bytes (mg_outmode d0 ++ [0]) ->
  implM usegs
    (mbind (mg_file_compress gops gfuel strerror (S fuel) (mg_outmode d0))
       (fun rc => if rc =? 0 then mbind (mg_file_uncompress gops gfuel strerror (S fuel))
                                    (fun ru => if ru =? 0 then top_rb_m fuel (d0 :: dr) else mret 0)
                  else mret 0)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x190)%Z)) fc None m3 (seg_rom usegs)).
Proof.
  intros fuel d0 dr Pd cs c si s mi m m3 sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hfuel Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm Hcells
    Hbuf Hfc MU WM Hmi3 Hall Hsz Hfirst.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  pose proof Hdat as (HP0 & HP1 & HPd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  assert (Hcl : gclientW c s (wz (sp0 - 16464)) (sp0 - 16464 + 16396) 20).
  { split; [left; rewrite unsigned_lit by lia; lia|]. unfold loc_away, LOCALE_CELL, RATP. lia. }
  destruct (Lcw c s m m3 [] (wz (sp0 - 16464)) tp lo (sp0 - 16464 + 16396) 20 Henv Hcl MU WM Hmi3) as [Henv3 Hfr3].
  assert (Hout : forall a, (a < sp0 - 16464 + 16396 \/ sp0 - 16464 + 16396 + 20 <= a) ->
                 outside [(sp0 - 16464 + 16396, sp0 - 16464 + 16396 + 20)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hofl3 : ofl_cells m3 0).
  { apply (ofl_cells_agree m m3 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hout.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr3 : stderr_wfileE m3).
  { apply (stderr_wfileE_agree m m3 Herr). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hout. lia. }
  assert (Htid3 : tid_cell m3).
  { apply (tid_cell_agree m m3 Htid). apply (tid_agree_munch _ m m3 MU). intros a Ha. apply Hout. unfold RATP in *.
    lia. }
  assert (Hfr0 : gframeW c s s m m3 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 16464)) tp lo s s m m3 (wz sp0) (wz (sp0 - 16464))
             [(sp0 - 16464 + 16396, sp0 - 16464 + 16396 + 20)] FC_X0);
      [exact Henv | exact Hfr3 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. apply Hout. lia. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm3.
  assert (Hcells3 : top_cells m3 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_transport usegs _ m m3 _ _ Hj MU WM).
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    - apply (rw_cells_transport usegs _ m m3 _ _ Hsv MU WM).
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (Hbuf3 : exists jb, rw_cells usegs m3 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb H]. exists jb. apply (rw_cells_transport usegs _ m m3 _ _ H MU WM).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (Hdb3 : bytes_at usegs m3 Pd (to_bytes (d0 :: dr))).
  { apply (bytes_at_agree usegs m m3 Pd _ Hdb). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hout.
    unfold to_bytes in Ha. rewrite length_map in Ha. unfold zlen in HPd. destruct (HPd a ltac:(lia)) as (_ & _ & Hl).
    lia. }
  destruct (outmode_ok d0) as (Hpm & Hfo & Hml).
  assert (Hmode3 : exists jm, rw_cells usegs m3 (sp0 - 16464 + 16396) [CB 20 jm]).
  { exists (cells_bytes cs). rewrite <- Hsz. exact (MgU.MgH.MgFu.rw_cells_one _ _ _ Hall). }
  assert (Hcstr : GzContracts.cstr usegs m3 (sp0 - 16464 + 16396) (mg_outmode d0)).
  { split; [| exact Hfo]. apply rw_cells_bytes_at in Hall.
    rewrite <- (firstn_skipn (length (mg_outmode d0 ++ [0])) (cells_bytes cs)) in Hall.
    apply bytes_at_app in Hall as [Hall _]. rewrite Hfirst in Hall. exact Hall. }
  eapply (top_fcu fuel (d0 :: dr) Pd (mg_outmode d0) c si s mi m3 sp0 lo O0);
    [exact Hdl | exact Hfuel | exact Hcstr | exact Hml | exact Hpm | exact Hdat | exact Hdb3 | exact Hsp | exact Hroom
    | exact HB | exact Henv0 | exact Henv3 | exact Hofl3 | exact Herr3 | exact Htid3 | exact Hfrm3 | exact Hcells3
    | exact Hbuf3 | exact Hmode3 | exact Hfc].
Qed.

(** The mode build at 0x16df4: memset(mode + 3, 0, 17), mode[0..1] = "wb", mode[2] = '0' + d[0] % 10, mode[3] by
    (d[0] / 10) % 5 (patch 0004: the NUL, or 'f' / 'h' / 'R' / 'F'); then [top_fcu]. *)
Lemma top_mode : forall (fuel : nat) (d : list Z) (Pd : Z)
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  1 <= zlen d <= MG_MAXSIZE -> Forall (fun x => 0 <= x < 256) d -> 49152 * Z.of_nat (S fuel) <= POS_MAX ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs
    (mbind (mg_file_compress gops gfuel strerror (S fuel) (mg_outmode (hd 0 d)))
       (fun rc => if rc =? 0 then mbind (mg_file_uncompress gops gfuel strerror (S fuel))
                                    (fun ru => if ru =? 0 then top_rb_m fuel d else mret 0)
                  else mret 0)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (sp0 - 16464 + 16396)) s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0xac)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel d Pd c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hbyt Hfuel Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm Hcells Hbuf
    Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  pose proof Hdat as (HP0 & HP1 & HPd).
  destruct d as [|d0 dr]; [unfold zlen in Hdl; cbn in Hdl; lia|].
  pose proof (Forall_inv Hbyt) as Hd0. cbv beta in Hd0. cbn [hd].
  (* the mode area as 3 + 17 bytes *)
  destruct Hmode as [jm Hm].
  pose proof Hm as [[Hmwf _] _]. cbn [cells_wf cell_wf] in Hmwf. destruct Hmwf as [Hjm _].
  assert (Hm2 : rw_cells usegs m (sp0 - 16464 + 16396) [CB 3 (firstn 3 jm); CB 17 (skipn 3 jm)]).
  { apply (MgU.MgH.MgFu.rw_cells_rebytes _ _ _ _ Hm).
    - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. split; [lia|]. split; [lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - reflexivity. }
  change [CB 3 (firstn 3 jm); CB 17 (skipn 3 jm)] with ([CB 3 (firstn 3 jm)] ++ [CB 17 (skipn 3 jm)]) in Hm2.
  apply MgU.P.F_fwritex.rw_cells_app in Hm2 as [Hm3 Hm17]. cbn [cells_size csize Nat.add] in Hm17.
  replace (sp0 - 16464 + 16396 + Z.of_nat 3) with (sp0 - 16464 + 16399) in Hm17 by lia.
  clear Hm.
  (* lui a0,4; addw a0,a0,23; add a0,sp,a0; li a2,17; li a1,0; memset(mode + 3, 0, 17) *)
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  unfold implM. apply impl_from_evt.
  do 6 zstep.
  eapply evt_cut; [eapply MgU.P.F_memset.memset_callZ; [exact Hm17 | exact Hmi | lia | lia | lia | lia] |].
  intros msm (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m2 & -> & MUM & WMM & MIM & FZ).
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0xc4)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0xc4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  change (Z.to_nat 17) with 17%nat in FZ.
  assert (Hout : forall a, (a < sp0 - 16464 + 16396 \/ sp0 - 16464 + 16416 <= a) ->
                 outside [(sp0 - 16464 + 16396, sp0 - 16464 + 16396 + 20)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (MU : munch [(sp0 - 16464 + 16396, sp0 - 16464 + 16396 + 20)] m m2).
  { apply (munch_weaken [(sp0 - 16464 + 16399, sp0 - 16464 + 16399 + 17)] _ m m2); [| exact MUM].
    intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  assert (Hm3' : rw_cells usegs m2 (sp0 - 16464 + 16396) [CB 3 (firstn 3 jm)]).
  { apply (rw_cells_transport usegs _ m m2 _ _ Hm3 MUM WMM).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (Hdb2 : bytes_at usegs m2 Pd (to_bytes (d0 :: dr))).
  { apply (bytes_at_agree usegs m m2 Pd _ Hdb). apply (agree_of_munch _ _ _ _ _ MUM). intros a Ha.
    cbn [outside]. split; [| exact I].
    unfold to_bytes in Ha. rewrite length_map in Ha. unfold zlen in HPd. destruct (HPd a ltac:(lia)) as (_ & _ & Hl).
    lia. }
  clear Hm3 Hm17.
  clear MUM.
  (* MU: the two stores come before the load, so the input's bytes ride through them (the stepper's transport needs
     the input apart from the frame as one disjunction) *)
  assert (HPdis : Pd + Z.of_nat (length (to_bytes (d0 :: dr))) <= lo \/ sp0 <= Pd).
  { unfold to_bytes. rewrite length_map.
    destruct (Z_lt_le_dec lo (Pd + Z.of_nat (length (d0 :: dr)))) as [Hlt|Hle]; [|left; exact Hle].
    right. destruct (Z_le_gt_dec Pd lo) as [Hle|Hgt].
    - destruct (HPd lo ltac:(unfold zlen; lia)) as (_ & _ & [Hx|Hx]); lia.
    - destruct (HPd Pd ltac:(unfold zlen in *; cbn [length] in *; lia)) as (_ & _ & [Hx|Hx]); lia. }
  (* lui a0,6; addi a0,a0,631; sh "wb",0(s2); sb zero,2(s2) *)
  do 3 zstep. zstep.
  change (le1 (wz 0)) with [Z_to_bv 8 0]. mem_after_store.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (bytes_at_read usegs mm Pd (to_bytes (d0 :: dr)) 0 1 Hdb2 ltac:(lia)
                  ltac:(unfold to_bytes; cbn [length map]; lia)) as RD end.
  unfold to_bytes in RD. cbn [map firstn skipn Z.to_nat] in RD. unfold wa in RD.
  pose proof RD as RD1. rewrite Z.add_0_r in RD1.
  clear Hdb2 HPdis.
  (* beqz s0: UBSan's null check on data (Pd <> 0) *)
  zstep. rewrite (bv_eqb_wz0 Pd) by lia. replace (Pd =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota.
  (* li a0,-2; lui a1,4; addiw a1,a1,12; add a1,sp,a1; bgeu a1,a0: UBSan's wrap check on mode + 2 *)
  do 5 zstep. ubchk_or_lit.
  (* lbu a1,0(s0); the release harness's arithmetic: d[0] % 10 (mul by 205, srli 11, mul by 10, subw) and d[0] % 4
     (andi 3); li a2,1 *)
  do 9 zstep.
  rewrite (unsigned8 d0) by lia.
  (* the two values the rest reads, each checked at all 256 values of d[0] (the first register value built from d[0]
     that equals it; z256_tac fails on every other one): the byte d[0] % 10 (a1) and the index d[0] % 4 (a0) *)
  match goal with |- context [wz ?E] =>
    lazymatch E with context [d0] => idtac end;
    replace E with (d0 mod 10) by (z256_tac d0) end.
  match goal with |- context [wz ?E] =>
    lazymatch E with context [d0] => idtac end;
    replace E with (d0 mod 4) by (z256_tac d0) end.
  (* sb d[0] % 10,2(s2) *)
  zstep.
  rewrite (le1_small8 (d0 mod 10)) by (pose proof (Z.mod_pos_bound d0 10 ltac:(lia)); lia).
  mem_after_store.
  (* mode[3] by d[0] % 4 (the release harness: the NUL, or 'f' / 'h' / 'R'), each store behind UBSan's wrap check
     on mode + 3 (against -4) *)
  assert (E5 : d0 mod 4 = 0 \/ d0 mod 4 = 1 \/ d0 mod 4 = 2 \/ d0 mod 4 = 3)
    by (pose proof (Z.mod_pos_bound d0 4 ltac:(lia)); lia).
  destruct E5 as [E5|[E5|[E5|E5]]]; rewrite E5.
  all: repeat ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x190)%Z) in lazymatch goal with
               | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 _)) _) =>
                   first [rewrite le1_small8 by lia | rewrite le1_lit64 by lia]; mem_after_store
               | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail
               | _ => zstep; ubchk_or_lit
               end)).
  all: ileave.
  all: lazymatch goal with
       | |- implM _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
         match goal with
         | H1 : rw_cells usegs mm ?A1 ?cs1, H2 : rw_cells usegs mm ?A2 ?cs2,
           HU : munch _ ?m0 mm, HW : wmono usegs ?m0 mm, HI : mem_inv usegs mm |- _ =>
           apply (top_mode_fin fuel d0 dr Pd (cs1 ++ cs2) c si s mi m mm sp0 lo O0);
             [ exact (proj2 Hdl) | exact Hfuel | exact Hdat | exact Hdb | exact Hsp | exact Hroom | exact HB
             | exact Henv0 | exact Henv | exact Hofl | exact Herr | exact Htid | exact Hfrm | exact Hcells | exact Hbuf
             | exact Hfc | exact HU | exact HW | exact HI
             | (apply MgU.P.F_fwritex.rw_cells_app; split; [exact H1|]; cbn [cells_size csize Nat.add];
                replace (sp0 - 16464 + 16396 + Z.of_nat 3) with (sp0 - 16464 + 16399) by lia; exact H2)
             | reflexivity
             | (apply bytes_eq_unsigned; unfold mg_outmode; rewrite E5;
                destruct (Z.eqb_spec (d0 mod 10) 0) as [E10|E10];
                [ rewrite E10; vm_compute; reflexivity
                | replace (d0 mod 10 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E10);
                  set (dg := d0 mod 10); clearbody dg; vm_compute; reflexivity ]) ]
         end
       end.
Qed.

(** The model after the write part: compress, uncompress on 0, the read-back on 0 again (fuel as [mg_fuzz_one] sets
    it). *)
Definition top_rest_m (d : list Z) : M GSt Z :=
  mbind (mg_file_compress gops gfuel strerror (S (S (Z.to_nat (zlen d)))) (mg_outmode (hd 0 d)))
    (fun rc => if rc =? 0 then mbind (mg_file_uncompress gops gfuel strerror (S (S (Z.to_nat (zlen d)))))
                                 (fun ru => if ru =? 0 then top_rb_m (S (Z.to_nat (zlen d))) d else mret 0)
               else mret 0).

(** The harness's size check: (size - 1 - 2^20) <u -2^20 exactly outside 1 .. 2^20. *)
Lemma size_check : forall n, 0 <= n < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 (n + -1048577)) (Z_to_bv 64 (-1048576)) = (n <? 1) || (MG_MAXSIZE <? n).
Proof.
  intros n Hn. unfold bv_ltu. rewrite !unsigned_lit_wrap. unfold MG_MAXSIZE.
  change ((-1048576) mod 2 ^ 64) with 18446744073708503040.
  destruct (Z.ltb_spec n 1) as [H1|H1]; [| destruct (Z.ltb_spec 1048576 n) as [H2|H2]]; cbn [orb].
  - replace (n + -1048577) with ((n + -1048577 + 2 ^ 64) + (-1) * 2 ^ 64) by lia.
    rewrite Z.mod_add, Z.mod_small by lia. apply Z.ltb_lt. lia.
  - rewrite Z.mod_small by lia. apply Z.ltb_lt. lia.
  - replace (n + -1048577) with ((n + -1048577 + 2 ^ 64) + (-1) * 2 ^ 64) by lia.
    rewrite Z.mod_add, Z.mod_small by lia. apply Z.ltb_ge. lia.
Qed.

Lemma top_fuel : forall d : list Z, zlen d <= MG_MAXSIZE -> 49152 * Z.of_nat (S (S (Z.to_nat (zlen d)))) <= POS_MAX.
Proof.
  intros d Hd. rewrite !Nat2Z.inj_succ, Z2Nat.id by (unfold zlen; lia). unfold POS_MAX, MG_MAXSIZE in *. lia.
Qed.

(** A client region stays a client region at a lower sp. *)
Lemma gclientW_lower : forall c s s' sp sp' A n,
  gclientW c s sp A n -> bv_unsigned sp' <= bv_unsigned sp -> gclientW c s' sp' A n.
Proof.
  intros c s s' sp sp' A n [H Hl] Hle. split; [| exact Hl].
  destruct H as [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H].
Qed.

(** The "failed fclose" line at 0x1701c after the output file's fclose failed, then the mode build. *)
Lemma top_werr : forall (d : list Z) (Pd : Z) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  1 <= zlen d <= MG_MAXSIZE -> Forall (fun x => 0 <= x < 256) d ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 16464)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs (mbind (mg_error (Some (str "failed fclose"))) (fun _ => top_rest_m d)) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (sp0 - 16464 + 16396)) s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x304)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros d Pd c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hbyt Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  (* fprintf(stderr, "%s: %s\n", prog, "failed fclose") *)
  unfold implM. apply impl_from_evt.
  do 9 zstep. ileave.
  eapply implM_bind.
  { pose proof (HER (Some (str "failed fclose")) s) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      apply msg_fclose_atS; [exact Hmi| rewrite unsigned_lit by lia; unfold GLOBALS_TOP in *; lia].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Herr' & Hrk)).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x328)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x328)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 16464 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Htid' : tid_cell m').
  { apply (tid_cell_agree m m' Htid). apply (tid_agree_after _ _ _ m m' _ _ Hfr1). exact tid_out_stderr. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 16464)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16464)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : top_cells m' (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hmode' : exists jm, rw_cells usegs m' (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hdb' : bytes_at usegs m' Pd (to_bytes d)).
  { apply (top_data_after0 c s s' m m' sp0 (sp0 - 16464) lo MG_STDERR_IV Pd d Hdat Hfr1); [lia | lia | | exact Hdb].
    intros a _ Ho. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  (* j 0x16df4, the mode build *)
  unfold implM. apply impl_from_evt. zstep. ileave.
  cbv beta. unfold top_rest_m.
  eapply (top_mode (S (Z.to_nat (zlen d))) d Pd c si s' mi m' sp0 lo O0);
    [exact Hdl | exact Hbyt | exact (top_fuel d (proj2 Hdl)) | exact Hdat | exact Hdb' | exact Hsp | exact Hroom
    | exact HB | exact Henv0 | exact Henv' | exact Hofl' | exact Herr' | exact Htid' | exact Hfrm' | exact Hcells'
    | exact Hbuf' | exact Hmode' | exact Hfc'].
Qed.

(** fclose(f) on the output FILE at 0x16ddc (s2 = the mode area first), the "failed fclose" line on -1, then the
    mode build. *)
Lemma top_fclose_w : forall (d : list Z) (Pd : Z) (f : mfile) (lk : Z)
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  1 <= zlen d <= MG_MAXSIZE -> Forall (fun x => 0 <= x < 256) d ->
  mf_wr f = true -> 3 <= mf_fd f < 2 ^ 31 -> rblock_range (mf_addr f) FILE_BLOCK ->
  wfile_st m (mf_addr f) (mf_fd f) lk (mf_buf f) -> lock_okH m (wz RATP) (mf_addr f) lk ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (mf_blk f) (wz (sp0 - 16464)) tp lo -> ofl_cells m (mf_addr f) -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs
    (mbind (mg_fclose f) (fun r => mbind (if r =? 0 then mret tt else mg_error (Some (str "failed fclose")))
                                         (fun _ => top_rest_m d))) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) (wz (mf_addr f)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x94)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros d Pd f lk c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hbyt Hwr Hfd Hrb Hwf Hlk Hdat Hdb Hsp Hroom HB Henv0 Henv Hofl Herr Htid Hfrm
    Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  (* lui a0,4; addw a0,a0,20; add s2,sp,a0; mv a0,s1; fclose(f) *)
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  eapply implM_bind.
  { pose proof (HFC f s lk Hwr Hfd) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [exact Hwf|]. split; [exact Hlk|]. split; [exact Hrb|].
      split; [exact Hofl| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s1 ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & (Ha0' & Hr & Hofl1 & Hrk)).
  subst ms1 b0. cbv beta in Henv1.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0xa8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0xa8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after fclose *)
  assert (HX : forall a, sp0 - 16464 <= a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a)
    by (intros a Ha; cbn [outside]; unfold OFL_HEAD; split; [lia| exact I]).
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m m1 Herr). apply (agree_gframeW _ _ _ m m1 _ _ _ _ Hfr); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m m1 Htid). apply (tid_agree_after _ _ _ m m1 _ _ Hfr). intros a Ha. cbn [outside].
    unfold OFL_HEAD, RATP in *. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s1 m m1 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (mf_blk f) (wz (sp0 - 16464)) tp lo s s1 m m1 (wz sp0) (wz (sp0 - 16464))
             [(OFL_HEAD, OFL_HEAD + 8)] FC_X0); [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm1.
  assert (Hcells1 : top_cells m1 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply HX. lia.
    - apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply HX. lia. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply HX. lia. }
  assert (Hmode1 : exists jm, rw_cells usegs m1 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply HX. lia. }
  assert (Hdb1 : bytes_at usegs m1 Pd (to_bytes d)).
  { apply (top_data_after0 c s s1 m m1 sp0 (sp0 - 16464) lo [(OFL_HEAD, OFL_HEAD + 8)] Pd d Hdat Hfr);
      [lia | lia | | exact Hdb].
    intros a _ Ho. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  destruct Hr as [-> | ->].
  - (* 0: bnez not taken, the mode build *)
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave.
    cbv_concl_beta_iota. change (0 =? 0) with true. cbv_concl_beta_iota.
    apply implM_retb. cbv beta. unfold top_rest_m.
    eapply (top_mode (S (Z.to_nat (zlen d))) d Pd c si s1 mi m1 sp0 lo O0);
      [exact Hdl | exact Hbyt | exact (top_fuel d (proj2 Hdl)) | exact Hdat | exact Hdb1 | exact Hsp | exact Hroom
      | exact HB | exact Henv0 | exact Henv1 | exact Hofl1 | exact Herr1 | exact Htid1 | exact Hfrm1 | exact Hcells1
      | exact Hbuf1 | exact Hmode1 | exact Hfc1].
  - (* -1: bnez to the "failed fclose" line *)
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave.
    cbv_concl_beta_iota. change (-1 =? 0) with false. cbv_concl_beta_iota.
    eapply (top_werr d Pd c si s1 mi m1 sp0 lo O0);
      [exact Hdl | exact Hbyt | exact Hdat | exact Hdb1 | exact Hsp | exact Hroom | exact HB | exact Henv0
      | exact Henv1 | exact Hofl1 | exact Herr1 | exact Htid1 | exact Hfrm1 | exact Hcells1 | exact Hbuf1
      | exact Hmode1 | exact Hfc1].
Qed.

(** fwrite(data, 1, size, f) at 0x16dc0 (s1 = f first): the whole input is written, so the "failed fwrite" line is
    not reached; then [top_fclose_w]. *)
Lemma top_fwrite : forall (d : list Z) (Pd : Z) (f : mfile) (lk : Z)
    (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  1 <= zlen d <= MG_MAXSIZE -> Forall (fun x => 0 <= x < 256) d ->
  mf_wr f = true -> mf_buf f = [] -> 3 <= mf_fd f < 2 ^ 31 -> rblock_range (mf_addr f) FILE_BLOCK ->
  wfile_st m (mf_addr f) (mf_fd f) lk [] -> lock_okH m (wz RATP) (mf_addr f) lk ->
  top_data c sp0 lo Pd d -> bytes_at usegs m Pd (to_bytes d) -> gclientW c s (wz (sp0 - 16464)) Pd (zlen d) ->
  sp0 mod 16 = 0 -> top_room lo (sp0 - 16464) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (mf_blk f) (wz (sp0 - 16464)) tp lo -> ofl_cells m (mf_addr f) -> stderr_wfileE m -> tid_cell m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> top_cells m (sp0 - 16464) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) ->
  (exists jm, rw_cells usegs m (sp0 - 16464 + 16396) [CB 20 jm]) -> frm0 fc ->
  implM usegs
    ('(w, f') <- mg_fwrite f d ;;
     (if w =? zlen d then mret tt else mg_error (Some (str "failed fwrite"))) ;;;
     r <- mg_fclose f' ;;
     (if r =? 0 then mret tt else mg_error (Some (str "failed fclose"))) ;;;
     top_rest_m d) s
    (top_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16464)) gp tp t0 t1 t2 (wz Pd) s1 (wz (mf_addr f)) a1 a2 a3 a4 a5 a6 a7 (wz (zlen d)) s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x78)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros d Pd f lk c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hdl Hbyt Hwr Hmb Hfd Hrb Hwf Hlk Hdat Hdb Hcl Hsp Hroom HB Henv0 Henv Hofl Herr Htid
    Hfrm Hcells Hbuf Hmode Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_nums _ _ _ _ _ _ _ Henv0) as (_ & _ & _ & _ & _ & N470 & _).
  rewrite unsigned_lit in N470 by lia.
  pose proof Hdat as (HP0 & HP1 & HPd).
  (* mv s1,a0; li a1,1; mv a0,s0; mv a2,s2; mv a3,s1; fwrite(data, 1, size, f) *)
  unfold implM. apply impl_from_evt.
  do 6 zstep. ileave.
  eapply implM_bind.
  { pose proof (HFW f Pd d s lk Hwr Hfd ltac:(rewrite Hmb; unfold zlen in *; cbn [length]; unfold MG_MAXSIZE in Hdl;
                                               lia)) as HR.
    unfold call_contract in HR. eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [rewrite Hmb; exact Hwf|]. split; [exact Hlk|]. split; [exact Hdb|].
      split; [exact Hcl|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [w f'] s1' ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & HR').
  subst ms1. cbn [fst snd] in HR'. destruct HR' as (Ha0' & Hw & Ef' & Hwf1 & Hrk). subst b0 w.
  cbv beta in Henv1.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x90)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x90)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Emf : mf_blk f' = mf_blk f) by (rewrite Ef'; reflexivity).
  assert (Ema : mf_addr f' = mf_addr f) by (rewrite Ef'; reflexivity).
  assert (Emd : mf_fd f' = mf_fd f) by (rewrite Ef'; reflexivity).
  assert (Emw : mf_wr f' = mf_wr f) by (rewrite Ef'; reflexivity).
  (* the world after fwrite *)
  assert (Hsta : ofl_cells m1 (mf_addr f) /\ stderr_wfileE m1).
  { apply (statics_afterE _ _ _ m m1 _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl1 Herr1].
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m m1 Htid). apply (tid_agree_after _ _ _ m m1 _ _ Hfr). intros; exact I. }
  assert (Hlk1 : lock_okH m1 (wz RATP) (mf_addr f) lk)
    by (apply (lock_okH_after _ _ _ m m1 _ _ _ _ Hfr); [intros; exact I| exact Hlk]).
  assert (Hfr0 : gframeW c s s1' m m1 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (mf_blk f) (wz (sp0 - 16464)) tp lo s s1' m m1 (wz sp0) (wz (sp0 - 16464)) [] FC_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm1.
  assert (Hcells1 : top_cells m1 (sp0 - 16464) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hb);
      [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hmode1 : exists jm, rw_cells usegs m1 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode as [jm Hb]. exists jm. apply (rw_cells_after _ _ _ m m1 _ _ _ _ Hfr Hb);
      [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hdb1 : bytes_at usegs m1 Pd (to_bytes d)).
  { apply (top_data_after0 c s s1' m m1 sp0 (sp0 - 16464) lo [] Pd d Hdat Hfr); [lia | lia | intros; exact I | exact Hdb]. }
  (* bne a0,s2: the whole input was written *)
  unfold implM. apply impl_from_evt.
  zstep.
  try (replace (bv_eqb (wz (zlen d)) (wz (zlen d))) with true
         by (symmetry; unfold bv_eqb; apply Z.eqb_eq; reflexivity)).
  first [if_lit | cbv_concl_beta_iota].
  ileave.
  rewrite Z.eqb_refl. cbv_concl_beta_iota. apply implM_retb.
  cbv beta. rewrite <- Ema.
  eapply (top_fclose_w d Pd f' lk c si s1' mi m1 sp0 lo O0);
    [exact Hdl | exact Hbyt | rewrite Emw; exact Hwr | rewrite Emd; exact Hfd | rewrite Ema; exact Hrb
    | rewrite Ema, Emd; exact Hwf1 | rewrite Ema; exact Hlk1 | exact Hdat | exact Hdb1 | exact Hsp | exact Hroom
    | exact HB | exact Henv0 | rewrite Emf; exact Henv1 | rewrite Ema; exact Hofl1 | exact Herr1 | exact Htid1
    | exact Hfrm1 | exact Hcells1 | exact Hbuf1 | exact Hmode1 | exact Hfc1].
Qed.

(** LLVMFuzzerTestOneInput(data, size) at 0x16d48 refines [mg_fuzz_one]. *)
Theorem top_ok : forall (d : list Z) (Pd : Z) (c : gcl) (s : GSt) (m : mem) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  genvW c s m [] sp tp lo -> top_room lo (bv_unsigned sp - 16464) -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  Forall (fun x => 0 <= x < 256) d -> top_data c (bv_unsigned sp) lo Pd d -> bytes_at usegs m Pd (to_bytes d) ->
  gclientW c s sp Pd (zlen d) ->
  a0 = wz Pd -> a1 = wz (zlen d) ->
  implM usegs (mg_fuzz_one gops gfuel strerror d) s
    (top_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_LLVMFuzzerTestOneInput)) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros Henv Hroom Hsp Hfc Hofl Herr Htid Hbyt Hdat Hdb Hcl Ha0 Ha1.
  subst a0 a1.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12).
  pose proof Hst as (Hlo0 & _ & _).
  unfold implM. apply impl_from_evt.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  (* the input's bytes, hidden from the stepper (it drops a bytes_at over a memory it stores to) *)
  assert (Hdb0 : True -> bytes_at usegs m Pd (to_bytes d)) by (intros _; exact Hdb). clear Hdb.
  carve_frame 48%nat Hst.
  (* add sp,sp,-2032; the five saves and ra *)
  do 7 zstep.
  set (sp0 := bv_unsigned sp) in *.
  (* the memory after the six stores (its generated name depends on the store count) *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mP end.
  (* the three page probes *)
  eapply (top_probe3 _ mP lo (sp0 + -48) (sp0 + -2032)); [lia | lia | lia | lia | exact Hst | exact Hmi |].
  intros m2 Hst2 Hmi2 MU2 WM2.
  assert (FR2 : rw_cells usegs m2 (sp0 + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_transport usegs _ mP m2 _ _ FR MU2 WM2).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (MU02 : munch [(lo, sp0)] m m2).
  { apply (munch_trans _ m mP m2 MU). apply (munch_weaken [(lo, sp0 + -48)] _ mP m2); [| exact MU2].
    intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  pose proof (wmono_trans usegs m mP m2 WM WM2) as WM02.
  clear FR MU2 WM2 MU WM Hst Hmi.
  (* add sp,sp,-2048; add sp,sp,-96: sp2 = sp0 - 16464 *)
  do 2 zstep.
  replace (sp0 + -2032 - 12288 + -2144) with (sp0 - 16464) by lia.
  (* the frame's cells, carved from the free stack: mode area, buf, junk *)
  destruct (stk_carve usegs m2 lo (sp0 + -48) 20 Hst2 ltac:(lia)) as (STm & jm & FRm).
  replace (sp0 + -48 - Z.of_nat 20) with (sp0 - 16464 + 16396) in STm, FRm by lia.
  destruct (stk_carve usegs m2 lo (sp0 - 16464 + 16396) (Z.to_nat 16384) STm ltac:(lia)) as (STb & jb & FRb).
  replace (sp0 - 16464 + 16396 - Z.of_nat (Z.to_nat 16384)) with (sp0 - 16464 + 12) in STb, FRb by lia.
  destruct (stk_carve usegs m2 lo (sp0 - 16464 + 12) 12 STb ltac:(lia)) as (STj & jj & FRj).
  replace (sp0 - 16464 + 12 - Z.of_nat 12) with (sp0 - 16464) in STj, FRj by lia.
  (* env at sp2 *)
  assert (MUt : munch ((lo, sp0) :: fp_of gaddr ([] : list (gptr * Z))) m m2).
  { apply (munch_weaken [(lo, sp0)]); [| exact MU02]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c s m m2 [] sp (wz (sp0 - 16464)) tp lo Henv
                ltac:(rewrite unsigned_lit by lia; unfold sp0; lia) MUt WM02 Hmi2) as Henv2.
  assert (Hlow : forall a, (a < lo \/ sp0 <= a) -> outside [(lo, sp0)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hofl2 : ofl_cells m2 0).
  { apply (ofl_cells_agree m m2 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU02). intros a Ha. apply Hlow.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr2 : stderr_wfileE m2).
  { apply (stderr_wfileE_agree m m2 Herr). apply (agree_of_munch _ _ _ _ _ MU02). intros a Ha. apply Hlow. lia. }
  assert (Htid2 : tid_cell m2).
  { apply (tid_cell_agree m m2 Htid). apply (tid_agree_munch _ m m2 MU02). intros a Ha. apply Hlow. unfold RATP in *.
    lia. }
  assert (Hfrm2 : gframeW c s s m m2 (wz sp0) FC_X0).
  { unfold sp0. rewrite Z_to_bv_bv_unsigned.
    apply (Lloc c s m m2 sp FC_X0 lo); [exact MU02 | exact WM02 | exists [], tp, lo; split; [exact Henv| lia]]. }
  pose proof Hdat as (HP0 & HP1 & HPd).
  assert (Hdb2 : bytes_at usegs m2 Pd (to_bytes d)).
  { apply (bytes_at_agree usegs m m2 Pd _ (Hdb0 I)). apply (agree_of_munch _ _ _ _ _ MU02). intros a Ha. apply Hlow.
    unfold to_bytes in Ha. rewrite length_map in Ha. unfold zlen in HPd. destruct (HPd a ltac:(lia)) as (_ & _ & Hl).
    exact Hl. }
  clear Hdb0.
  assert (Hcells2 : top_cells m2 (sp0 - 16464) s4 s3 s2 s1 s0 ra).
  { split; [exists jj; exact FRj|]. replace (sp0 - 16464 + 16416) with (sp0 + -48) by lia. exact FR2. }
  assert (Hbuf2 : exists jb, rw_cells usegs m2 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]) by (exists jb; exact FRb).
  assert (Hmode2 : exists jm, rw_cells usegs m2 (sp0 - 16464 + 16396) [CB 20 jm]) by (exists jm; exact FRm).
  clear STm STb STj FRm FRb FRj FR2 MUt.
  (* mv s2,a1; lui a1,0xfff00; addw a2,a1,-1; add a2,s2,a2; bltu a2,a1: the size check *)
  do 5 zstep.
  assert (Hzl : 0 <= zlen d < 2 ^ 63) by (unfold zlen in *; lia).
  rewrite (size_check (zlen d) Hzl).
  assert (Henv0 : genvW c s m [] (wz sp0) tp lo) by (unfold sp0; rewrite Z_to_bv_bv_unsigned; exact Henv).
  unfold mg_fuzz_one.
  destruct ((zlen d <? 1) || (MG_MAXSIZE <? zlen d)) eqn:Hsz; cbv_concl_beta_iota.
  { (* out of range: return 0 *)
    ileave. apply implM_ret.
    apply (top_ret c s s m m2 sp0 lo [] []);
      [exact Hroom | exact NB | exact Henv0 | exact Henv2 | exact Hofl2 | exact Herr2 | exact Hfrm2 | exact Hcells2
      | exact Hbuf2 | exact Hmode2 | exact Hfc]. }
  apply orb_false_iff in Hsz as [Hs1 Hs2]. apply Z.ltb_ge in Hs1, Hs2.
  assert (Hdl : 1 <= zlen d <= MG_MAXSIZE) by lia.
  (* mv s0,a0; auipc a0; auipc a1; add a0 (IN_NAME); add a1 ("w"); fopen(IN_NAME, "w") *)
  do 6 zstep. ileave.
  cbv zeta.
  unfold mg_fopen_at.
  eapply implM_bind.
  { pose proof (HFOwr IN_NAME STR_IN s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv2.
    - split; [reflexivity|]. split; [exact ro_str_in|]. split; [exact ro_slack_in|]. split; [reflexivity|].
      split; [reflexivity| exact Hofl2].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16464) with (sp0 + (-1029) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros o s1' ms1 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1
                     & m1 & Ems & Hfc1 & Henv1 & Hfr & Hkp & HR').
  subst ms1.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x74)%Z))) with (wz (symaddr (Symbols.Ubsan.s_LLVMFuzzerTestOneInput + 0x74)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after fopen *)
  assert (Hst1 : forall a, lo <= a -> outside (OFL_IV ++ ERRNO_IV) a)
    by (intros a Ha; unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO; cbn [outside app]; repeat split; lia).
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m2 m1 Herr2). apply (agree_gframeW _ _ _ m2 m1 _ _ _ _ Hfr); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app].
    repeat split; lia. }
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m2 m1 Htid2). apply (tid_agree_after _ _ _ m2 m1 _ _ Hfr). intros a Ha.
    unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RATP in *. cbn [outside app]. repeat split; lia. }
  assert (Hfr0 : gframeW c s s1' m2 m1 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m2 [] (wz (sp0 - 16464)) tp lo s s1' m2 m1 (wz sp0) (wz (sp0 - 16464))
             (OFL_IV ++ ERRNO_IV) FC_X0); [exact Henv2 | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm2 Hfr0) as Hfrm1.
  assert (Hcells1 : top_cells m1 (sp0 - 16464) s4 s3 s2 s1 s0 ra).
  { destruct Hcells2 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m2 m1 _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst1. lia.
    - apply (rw_cells_after _ _ _ m2 m1 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst1. lia. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 16464 + 12) [CB (Z.to_nat 16384) jb]).
  { destruct Hbuf2 as [jb0 Hb]. exists jb0. apply (rw_cells_after _ _ _ m2 m1 _ _ _ _ Hfr Hb);
      [rewrite unsigned_lit by lia; lia|]. intros a Ha. apply Hst1. lia. }
  assert (Hmode1 : exists jm, rw_cells usegs m1 (sp0 - 16464 + 16396) [CB 20 jm]).
  { destruct Hmode2 as [jm0 Hb]. exists jm0. apply (rw_cells_after _ _ _ m2 m1 _ _ _ _ Hfr Hb);
      [rewrite unsigned_lit by lia; lia|]. intros a Ha. apply Hst1. lia. }
  assert (Hdb1 : bytes_at usegs m1 Pd (to_bytes d)).
  { apply (top_data_after0 c s s1' m2 m1 sp0 (sp0 - 16464) lo (OFL_IV ++ ERRNO_IV) Pd d Hdat Hfr);
      [lia | lia | | exact Hdb2].
    intros a _ Ho. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  destruct o as [g|e]; cbv beta iota in Henv1.
  2: { (* NULL: beqz a0 to the block that sets a0 = IN_NAME and falls into the perror call *)
    destruct HR' as (Ha0 & Hen & Hofl1). subst b0.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. do 2 zstep. ileave. cbv_concl_beta_iota.
    eapply (top_perror IN_NAME STR_IN e c s s1' m m1 sp0 lo [] []);
      [vm_compute; reflexivity | exact ro_str_in | exact ro_slack_in | exact Hsp | exact Hroom | exact NB | exact Henv0
      | exact Henv1
      | exact Hofl1 | exact Herr1 | exact Hen | exact Hfrm1 | exact Hcells1 | exact Hbuf1 | exact Hmode1
      | exact Hfc1]. }
  (* the output FILE: beqz not taken, fwrite *)
  destruct HR' as (Ha0 & Hwr & Hmb & Hfd & Hrb & Hofl1 & Hal & lk & Hlk01 & Hwf). subst b0.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr g) FILE_BLOCK Henv1 ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr g)) with (mf_addr g) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  assert (Hlk : lock_okH m1 (wz RATP) (mf_addr g) lk) by exact (lock_okH_of m1 (mf_addr g) lk Hlk01 Hal Htid1).
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 (mf_addr g)) by lia.
  replace (mf_addr g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota. ileave.
  eapply (top_fwrite d Pd g lk c s s1' m m1 sp0 lo []);
    [exact Hdl | exact Hbyt | exact Hwr | exact Hmb | exact Hfd | exact Hrb | exact Hwf | exact Hlk | exact Hdat
    | exact Hdb1 | apply (gclientW_lower c s s1' sp (wz (sp0 - 16464)) Pd (zlen d) Hcl); rewrite unsigned_lit by lia;
                   unfold sp0; lia
    | exact Hsp | exact Hroom | exact NB | exact Henv0 | exact Henv1 | exact Hofl1 | exact Herr1 | exact Htid1
    | exact Hfrm1 | exact Hcells1 | exact Hbuf1 | exact Hmode1 | exact Hfc1].
Qed.

End Top.
