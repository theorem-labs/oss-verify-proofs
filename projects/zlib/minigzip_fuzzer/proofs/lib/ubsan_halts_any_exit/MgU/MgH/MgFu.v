(** * MgH.MgFu — minigzip S2 (       ): file_uncompress (0x16bb4) refines [mg_file_uncompress].
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)

    The frame (1072 bytes below the entry sp0, sp2 = sp0 - 1072): junk at sp2, buf[1024] at sp2 + 8, the saves
    s3 s2 s1 s0 ra at sp0 - 40.  file = OUT_NAME in rodata (STR_OUT).  strlen(file) is 27, so the name check passes;
    snprintf copies OUT_NAME into buf; strcmp(file + 24, ".gz") is 0, so buf[24] = 0 (buf = IN_NAME), infile = file,
    outfile = buf; none of these is a model step.  Then gzopen(file, "rb") (the "can't gzopen" line and 0 on NULL),
    fopen(buf, "wb") (on NULL: perror(file), then gzclose(in), its result ignored, and 0: the 0003 r2 build, whose
    two inserted words at 0x16d38 move every later address by 8), gz_uncompress (MgGzu), unlink(file), 0.  The callees are MgCallees' / MgCallees2's shapes and [mgc_gzopen_ro] (gzopen on a rodata path,
    S1's statement asks the path's slack above sp:                    ), Section hypotheses until their bridges
    land; strlen is GzBridgesTW's; the read handle's facts are MgGzopenRd's leaf lemmas. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require GzLibPS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgGzopenRd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFcS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzClose GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import UbChk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** OUT_NAME and the literals in rodata. *)
Lemma ro_str_out : ro_str STR_OUT OUT_NAME.
Proof. split; [apply ro_chk_ok; vm_compute; reflexivity| exact out_name_bytes]. Qed.

Lemma ro_str_out24 : ro_str (STR_OUT + 24) (str ".gz").
Proof. split; [apply ro_chk_ok; vm_compute; reflexivity| cbn; repeat constructor; lia]. Qed.

Lemma ro_str_rb : ro_str STR_RB [114; 98].
Proof. split; [apply ro_chk_ok; vm_compute; reflexivity| repeat constructor; lia]. Qed.

(** The six rodata bytes after OUT_NAME's NUL up to the next 8-byte boundary ("invali" of "invalid distance"). *)
Lemma ro_out_slack : ro_bytes usegs (STR_OUT + zlen OUT_NAME + 1) (map (Z_to_bv 8) [105; 110; 118; 97; 108; 105]).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

Lemma ro_slack_out : ro_slack STR_OUT OUT_NAME.
Proof.
  exists (map (Z_to_bv 8) [105; 110; 118; 97; 108; 105]). split; [exact ro_out_slack|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.

(** Cells with the same bytes and size describe the same memory. *)
Lemma rw_cells_rebytes : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  cells_size cs' = cells_size cs -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite Eb; exact Hb]| rewrite Es; exact Hw].
Qed.

(** buf after snprintf, cut at OUT_NAME's '.' (buf[24]), the byte file_uncompress clears. *)
Lemma fu_buf_split : forall m A jn,
  rw_cells usegs m A [CB (length (OUT_NAME ++ [0])) (to_bytes (OUT_NAME ++ [0])); CB (1024 - length (OUT_NAME ++ [0])) jn] ->
  rw_cells usegs m A [CB 24 (to_bytes IN_NAME); C1 (Z_to_bv 8 46); CB 3 (to_bytes [103; 122; 0]); CB 996 jn].
Proof.
  intros m A jn H. pose proof H as [[(_ & Hl & _) _] _]. cbn [cell_wf] in Hl.
  apply (rw_cells_rebytes _ _ _ _ H).
  - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [| exact I].
    rewrite Hl. reflexivity.
  - cbn [cells_bytes cbytes]. rewrite (app_assoc (to_bytes IN_NAME)), (app_assoc (to_bytes IN_NAME ++ [Z_to_bv 8 46])).
    f_equal; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** buf with buf[24] cleared: IN_NAME and its NUL, then at least 999 readable bytes. *)
Lemma fu_in_name : forall m A jn b,
  rw_cells usegs m A [CB 24 (to_bytes IN_NAME); C1 b; CB 3 (to_bytes [103; 122; 0]); CB 996 jn] -> b = Z_to_bv 8 0 ->
  bytes_at usegs m A (to_bytes (IN_NAME ++ [0]))
  /\ (exists sl, bytes_at usegs m (A + zlen IN_NAME + 1) sl /\ (- (A + zlen IN_NAME + 1)) mod 8 <= Z.of_nat (length sl)).
Proof.
  intros m A jn b H ->.
  change [CB 24 (to_bytes IN_NAME); C1 (Z_to_bv 8 0); CB 3 (to_bytes [103; 122; 0]); CB 996 jn]
    with ([CB 24 (to_bytes IN_NAME); C1 (Z_to_bv 8 0)] ++ [CB 3 (to_bytes [103; 122; 0]); CB 996 jn]) in H.
  apply MgU.P.F_fwritex.rw_cells_app in H as [H1 H2].
  pose proof H2 as [[(_ & Hl & _) _] _]. cbn [cell_wf] in Hl.
  apply rw_cells_bytes_at in H1. apply rw_cells_bytes_at in H2.
  cbn [cells_bytes cbytes cells_size csize Nat.add] in H1, H2.
  assert (E : zlen IN_NAME = 24) by reflexivity. rewrite E.
  split.
  - replace (to_bytes (IN_NAME ++ [0])) with (to_bytes IN_NAME ++ [Z_to_bv 8 0] ++ []) by (vm_compute; reflexivity).
    exact H1.
  - exists (to_bytes [103; 122; 0] ++ jn ++ []). split.
    + change (Z.of_nat 25) with 25 in H2. replace (A + 24 + 1) with (A + 25) by lia. exact H2.
    + unfold to_bytes. rewrite !length_app, length_map, Hl. cbn [length].
      pose proof (Z.mod_pos_bound (- (A + 24 + 1)) 8 ltac:(lia)). lia.
Qed.

(** Any cells as one byte run. *)
Lemma rw_cells_one : forall m A cs, rw_cells usegs m A cs -> rw_cells usegs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs H. pose proof H as [[Hwf _] _].
  apply (rw_cells_rebytes _ _ _ _ H).
  - cbn [cells_wf cell_wf]. split; [exact (cells_bytes_length cs Hwf)| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
  - cbn [cells_size csize]. lia.
Qed.

Section Fu.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
(** U4: musl strlen's callee contract at MU (GzBridgesTW's br_strlenW at [usegs]); the A-world bridge at MU is
    U6's. *)
Hypothesis br_strlenW_u : forall cstk : gz_callee -> Z, MgU.GzP.GzLibPS.strlen_cspec cstk gaddr genvW gframeW.
(** U4: the gz handle's representation keeps under unchanged memory, at MU.  The plain proofs (DInstance.zrdf_keep,
    IInstRSi.zriPI_keep) are stated at the plain image; their MU forms come with U2 / U6's instance. *)
Hypothesis grW_zrd_keep_law : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks.
Hypothesis grW_zri_keep_law : zri_keep_law usegs gaddr (IInstRUi.zriUI gaddr) gr_iblocks.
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
Variable errno_is : mem -> Z -> Prop.
Variables stk_fprintf stk_snprintf stk_strcmp stk_fopen stk_perror stk_unlink : Z.
Hypothesis HER : mgc_errorS stk_fprintf.
Hypothesis HFW : mgc_fwriteL.
Hypothesis HFC : mgc_fclose_wL.
Hypothesis HSN : mgc_snprintf_s stk_snprintf.
Hypothesis HSC : mgc_strcmp stk_strcmp.
Hypothesis HFO : mgc_fopen_w errno_is stk_fopen.
Hypothesis HPE : mgc_perror errno_is strerror stk_perror.
Hypothesis HCG : mgc_cant_gzopen stk_fprintf.
Hypothesis HUL : mgc_unlink stk_unlink.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation stack_of := MgU.GzH.GzStackTableMU.gzio_stack_of_mu.
Local Notation owned' := (owned gr_dblocks gr_iblocks).
Local Notation gzf' := (gzf usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).

(** gzopen(P, mode) with the path and the mode in rodata: S1's [gzopen_stmt] (GzContracts) at the instance, its
    slack after the path's NUL in rodata instead of above sp (                   ); the post word for word. *)
Definition mgc_gzopen_ro : Prop :=
  forall (path mode : list Z) (P Mo : Z),
  zlen path < 32 -> zlen mode < 2 ^ 20 ->
  call_contract usegs genvW gframeW (gzio_pc_u FGzopen) (stack_of FGzopen) (owned' None) (gzopen gops path mode) [] []
    (fun r => owned' r)
    (fun _ s m sp a0 a1 _ _ _ _ _ _ =>
       GzContracts.cstr usegs m P path /\ ro_bytes usegs P (gz_bytes (path ++ [0]))
       /\ (exists sl, bytes_at usegs m (P + zlen path + 1) sl /\ ro_bytes usegs (P + zlen path + 1) sl
                      /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length sl))
       /\ GzContracts.cstr usegs m Mo mode /\ ro_bytes usegs Mo (gz_bytes (mode ++ [0]))
       /\ a0 = wz P /\ a1 = wz Mo)
    (fun r s' m' a0' => exists file, gzf' s' m' file r /\ a0' = wz file /\ open_ok r /\ api_ok r).
Hypothesis HGO : mgc_gzopen_ro.

(** MgGzu's named msg_short hypothesis (       , route (a')). *)
Hypothesis HMSr : forall g : G, api_okG (Some g) -> g_mode g = GZ_READ -> msg_okZ g.

(** The stack file_uncompress's callees need below sp2. *)
Definition fu_room (lo sp2 : Z) : Prop :=
  lo <= sp2 - gr_csMg CStrlen /\ lo <= sp2 - stk_snprintf /\ lo <= sp2 - stk_strcmp /\ lo <= sp2 - stack_of FGzopen
  /\ lo <= sp2 - stk_fopen /\ lo <= sp2 - stk_perror /\ lo <= sp2 - stk_fprintf /\ lo <= sp2 - stk_unlink
  /\ gzu_room stk_fprintf lo (sp2 - 49216) /\ lo <= sp2.

(** The frame's cells but buf: junk, the five saves (s3 s2 s1 s0 ra at entry). *)
Definition fu_cells (m : mem) (sp2 : Z) (r3 r2 r1 r0 rr : word) : Prop :=
  (exists j : list byte, rw_cells usegs m sp2 [CB 8 j])
  /\ rw_cells usegs m (sp2 + 1032) [C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].

(** file_uncompress's return: the four saves back, sp back, the open-file list empty, stderr as perror needs it, the
    result (0 or -1) in a0.  What it owns after is any list: fopen's NULL leaves the gz handle open. *)
Definition fu_post (c : gcl) (si : GSt) (mi : mem) (sp0 lo : Z) (ra gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    : Z -> GSt -> machine_state -> Prop :=
  fun r s' ms' => exists O' : list (gptr * Z),
    gz_post usegs genvW gframeW ra (wz sp0) gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 c si mi lo FC_X0 []
      (fun _ : Z => O') (fun r s' m' a0' => a0' = wz r /\ ofl_cells m' 0 /\ stderr_wfileE m' /\ (r = 0 \/ r = -1))
      r s' ms'.

(** The frame's cells are free stack. *)
Lemma fu_cells_stk : forall m sp2 r3 r2 r1 r0 rr,
  fu_cells m sp2 r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp2 + 8) [CB 1024 jb]) -> stk usegs m sp2 (sp2 + 1072).
Proof.
  intros m sp2 r3 r2 r1 r0 rr ((j & Hj) & Hsv) (jb & Hb).
  pose proof (stk_of_rw_cells usegs _ _ _ Hj) as S1. pose proof (stk_of_rw_cells usegs _ _ _ Hb) as S2.
  pose proof (stk_of_rw_cells usegs _ _ _ Hsv) as S3.
  cbn [cells_size csize Nat.add] in S1, S2, S3.
  lazymatch type of S1 with stk _ _ _ ?h => replace h with (sp2 + 8) in S1 by lia end.
  lazymatch type of S2 with stk _ _ _ ?h => replace h with (sp2 + 1032) in S2 by lia end.
  lazymatch type of S3 with stk _ _ _ ?h => replace h with (sp2 + 1072) in S3 by lia end.
  pose proof (stk_merge usegs m _ _ _ S1 S2 ltac:(destruct S1 as (A & B & _); destruct S2 as (C & D & _); lia)) as S12.
  exact (stk_merge usegs m _ _ _ S12 S3 ltac:(destruct S12 as (A & B & _); destruct S3 as (C & D & _); lia)).
Qed.

(** The return at 0x16cac: a0 = 0, the five loads, sp back by 1072, ret. *)
Lemma fu_ret : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  fu_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> gframeW c si s mi m (wz sp0) FC_X0 ->
  fu_cells m (sp0 - 1072) r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 8) [CB 1024 jb]) -> frm0 fc ->
  evt usegs (fu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 0 s)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xf8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r3 r2 r1 r0 rr F fc Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (fu_cells_stk _ _ _ _ _ _ _ Hcells Hbuf) as Hstk.
  destruct Hcells as (Hj & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  do 8 zstep.
  replace (sp0 - 1072 + 1072) with sp0 by lia.
  replace (sp0 - 1072 + 1072) with sp0 in Hstk by lia.
  apply evt_done. unfold fu_post, gz_post. exists O.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m O (wz sp0) (wz (sp0 - 1072)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; [reflexivity|].
    split; [assumption|]. split; [assumption| left; reflexivity].
Qed.

(** The -1 return at file_uncompress + 0x18c: a0 = -1, j to the five loads of [fu_ret], sp back by 1072, ret. *)
Lemma fu_retm1 : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 O : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  fu_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m O (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> gframeW c si s mi m (wz sp0) FC_X0 ->
  fu_cells m (sp0 - 1072) r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 8) [CB 1024 jb]) -> frm0 fc ->
  evt usegs (fu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) s)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x18c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 O ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r3 r2 r1 r0 rr F fc Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (fu_cells_stk _ _ _ _ _ _ _ Hcells Hbuf) as Hstk.
  destruct Hcells as (Hj & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  do 9 zstep.
  replace (sp0 - 1072 + 1072) with sp0 by lia.
  replace (sp0 - 1072 + 1072) with sp0 in Hstk by lia.
  apply evt_done. unfold fu_post, gz_post. exists O.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m O (wz sp0) (wz (sp0 - 1072)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; [reflexivity|].
    split; [assumption|]. split; [assumption| right; reflexivity].
Qed.

(** perror(file) (fopen gave NULL with errno [e]), then gzclose(in) on the read handle [g] at [file] (s2), its result
    ignored (mv a0,s2; jal gzclose), then -1 ([fu_retm1]). *)
Lemma fu_perror : forall (e : Z) (g : G) (file : Z) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> fu_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (owned' (Some g)) (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> errno_is m e ->
  gzf' s m file (Some g) -> api_okG (Some g) -> rd_okG rd_file (Some g) s -> g_mode g = GZ_READ ->
  gframeW c si s mi m (wz sp0) FC_X0 ->
  fu_cells m (sp0 - 1072) r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 8) [CB 1024 jb]) -> frm0 fc ->
  implM usegs (mbind (mg_perror strerror OUT_NAME e) (fun _ => mbind (gzclose gops gfuel (Some g)) (fun _ => mret (-1)))) s
    (fu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 (wz STR_OUT) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz file) s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x17c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros e g file c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Henv Hofl Herr Hen Hgzf Hapi Hrd Hmd Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HPE OUT_NAME STR_OUT e s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact Herr|]. split; [exact Hen|]. split; [exact ro_str_out|].
      split; [exact ro_slack_out| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x184)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x184)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  (* the world after perror *)
  assert (Hst : forall a, sp0 - 1072 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (owned' (Some g)) (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072))
             MG_STDERR_IV FC_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fu_cells m' (sp0 - 1072) r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* the read handle survives perror: its blocks are the caller's (perror writes stderr's FILE only) *)
  assert (Hgzf' : gzf' s' m' file (Some g)).
  { assert (Hk : keeps usegs (fp_of gaddr (owned' (Some g))) m m').
    { apply (keeps_add_gframeW (owned' (Some g)) c s s' m m' (wz (sp0 - 1072)) MG_STDERR_IV Hfr).
      intros a Ha. destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha) as [A1 A2].
      unfold MG_STDERR_IV in *. cbn [outside]. split; [lia| exact I]. }
    apply (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s' m m' file g Hgzf (proj1 (Hapi g eq_refl))).
    apply (keeps_incl usegs _ _ m m' Hk). apply incl_refl. }
  pose proof (proj2 (proj1 (gframeW_gframe _ _ _ _ _ _ _) Hfr1)) as Hrk.
  assert (Hrd' : rd_okG rd_file (Some g) s') by (intros g0 E Hm; apply Hrk; apply Hrd; assumption).
  clear Hkp.
  (* mv a0,s2; gzclose(in) at 0x16d3c *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (grM_gzclose_rd vsnprintf gfuel (Some g) file Hapi
                  ltac:(intros g0 E; injection E as <-; exact Hmd)) as HR.
    unfold gz_contract, call_contract in HR.
    eapply HR.
    - exact Henv'.
    - split; [split; [exact Hgzf'| reflexivity]| exact Hrd'].
    - rewrite unsigned_lit by lia. destruct Hr9 as (G1 & G2 & G3 & G4 & G5).
      vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzclose). lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros [fin' rc] s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp & (Ha0 & Hrc & Hafter & Hnone)).
  subst ms''. cbn [fst snd] in *.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x18c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x18c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  rewrite (Hnone g eq_refl Hmd) in Henv''. cbn [owned] in Henv''.
  (* the world after gzclose *)
  assert (Hsta : ofl_cells m'' 0 /\ stderr_wfileE m'').
  { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr'); try assumption; intros; exact I. }
  destruct Hsta as [Hofl'' Herr''].
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) FC_X0).
  { apply (gframeW_upE c s' m' (owned' (Some g)) (wz (sp0 - 1072)) tp lo s' s'' m' m'' (wz sp0) (wz (sp0 - 1072)) []
             FC_X0); [exact Henv' | exact Hfr' | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : fu_cells m'' (sp0 - 1072) r3 r2 r1 r0 rr).
  { destruct Hcells' as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf'' : exists jb, rw_cells usegs m'' (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf' as [jb Hb]. exists jb.
    apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  (* li a0,-1; j to the epilogue: the model's -1 *)
  apply implM_ret.
  apply (fu_retm1 c si s'' mi m'' sp0 lo O0 []); assumption.
Qed.

(** The "can't gzopen" line (gzopen gave NULL), then (j to file_uncompress + 0x18c) -1 ([fu_retm1]). *)
Lemma fu_cant : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> fu_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> fu_cells m (sp0 - 1072) r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 1072 + 8) [CB 1024 jb]) -> frm0 fc ->
  implM usegs (mbind (stderr_fprintf (pieces_cant_gzopen OUT_NAME)) (fun _ => mret (-1)))
    s (fu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 (wz STR_OUT) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x158)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  (* fprintf(stderr, "%s: can't gzopen %s\n", prog, infile) *)
  unfold implM. apply impl_from_evt.
  do 8 zstep. ileave.
  eapply implM_bind.
  { pose proof (HCG OUT_NAME STR_OUT s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact out_name_bytes|].
      split; [right; split; [exact ro_str_out| exact ro_slack_out]| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x178)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x178)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst : forall a, sp0 - 1072 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fu_cells m' (sp0 - 1072) r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* j to file_uncompress + 0x18c, the model's -1 *)
  apply implM_ret. zstep.
  apply (fu_retm1 c si s' mi m' sp0 lo O0 []); assumption.
Qed.

(** gz_uncompress(in, out) at 0x16c98 (gzopen gave a read handle, fopen a write FILE), unlink(file), then 0. *)
Lemma fu_main : forall (fuel : nat) (out : mfile) (lk : Z) (g : G) (file : Z) (c : gcl) (si s : GSt) (mi m : mem)
    (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_wr out = true -> 3 <= mf_fd out < 2 ^ 31 -> rblock_range (mf_addr out) FILE_BLOCK ->
  49152 * Z.of_nat fuel <= POS_MAX -> gz_room (Some g) (49152 * Z.of_nat fuel) ->
  gzf' s m file (Some g) -> api_okG (Some g) -> rd_okG rd_file (Some g) s -> g_mode g = GZ_READ ->
  wfile_st m (mf_addr out) (mf_fd out) lk (mf_buf out) -> lock_okH m (wz RATP) (mf_addr out) lk ->
  sp0 mod 16 = 0 -> fu_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (owned' (Some g) ++ mf_blk out) (wz (sp0 - 1072)) tp lo ->
  ofl_cells m (mf_addr out) -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> fu_cells m (sp0 - 1072) r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 1072 + 8) [CB 1024 jb]) -> frm0 fc ->
  implM usegs (mbind (mg_gz_uncompress gops gfuel fuel (Some g) out) (fun _ => mbind (mg_unlink OUT_NAME) (fun _ => mret 0)))
    s (fu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 (wz STR_OUT) (wz STR_OUT) (wz (mf_addr out)) a1 a2 a3 a4 a5 a6 a7
             s2 (wz file) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xe4)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel out lk g file c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r3 r2 r1 r0 rr F fc Hwr Hfd Hrb Hpm Hgr Hgzf Hapi Hrd Hmd Hwf Hlk Hsp Hroom HB Henv0 Henv Hofl Herr
    Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  (* mv a1,a0; mv a0,s2; gz_uncompress(in, out) *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  eapply implM_bind.
  { eapply (gzu_ok grW_zrd_keep_law grW_zri_keep_law grM_gzclose_rd grM_gzread grM_gzerror2 vsnprintf gfuel stk_fprintf lk
              HFW HER HFC HMSr fuel (Some g) file out);
      [ exact Henv | rewrite unsigned_lit by lia; exact Hr9
      | rewrite unsigned_lit by lia; replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia; rewrite Z.mod_add by lia;
        exact Hsp
      | exact Hfc | exact Hwr | exact Hfd | exact Hrb | exact Hpm | exact Hgr | exact Hgzf | exact Hapi | exact Hrd
      | intros g0 E; injection E as <-; exact Hmd | discriminate | exact Hwf | exact Hlk | exact Hofl | exact Herr
      | reflexivity | reflexivity ]. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Hofl' & Herr')).
  subst ms'.
  rewrite (unsigned_lit (sp0 - 1072)) in Henv', Hfr |- * by lia.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xf0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xf0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after gz_uncompress *)
  assert (Hst : forall a, sp0 - 1072 <= a -> outside GZU_X0 a)
    by (intros a Ha; unfold GZU_X0, MG_STDERR_IV, OFL_HEAD; cbn [outside app]; split; [lia| split; [lia| exact I]]).
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk out) (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072))
             GZU_X0 FC_X0); [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, GZU_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fu_cells m' (sp0 - 1072) r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* unlink(file) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HUL OUT_NAME STR_OUT s' ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv'.
    - split; [reflexivity|]. split; [exact ro_str_out|]. split; [exact ro_slack_out| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros r s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & Ha0).
  subst ms'' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xf8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xf8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst' : forall a, sp0 - 1072 <= a -> outside ERRNO_IV a)
    by (intros a Ha; unfold ERRNO_IV, RERRNO; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m'' 0 /\ stderr_wfileE m'').
  { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr'); try assumption; intros a Ha; unfold ERRNO_IV, RERRNO, OFL_LOCK in *;
      cbn [outside]; (split; [lia| exact I]). }
  destruct Hsta as [Hofl'' Herr''].
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) FC_X0).
  { apply (gframeW_upE c s' m' [] (wz (sp0 - 1072)) tp lo s' s'' m' m'' (wz sp0) (wz (sp0 - 1072)) ERRNO_IV FC_X0);
      [exact Henv' | exact Hfr' | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : fu_cells m'' (sp0 - 1072) r3 r2 r1 r0 rr).
  { destruct Hcells' as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia.
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia. }
  assert (Hbuf'' : exists jb, rw_cells usegs m'' (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf' as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst'. lia. }
  (* 0x16cac: li a0,0, the epilogue; the model's 0 *)
  apply implM_ret.
  apply (fu_ret c si s'' mi m'' sp0 lo O0 []); assumption.
Qed.

(** file_uncompress(file) at 0x16bb4: the prologue, strlen(file) and the name check, snprintf, strcmp and buf[24] = 0,
    gzopen(file, "rb"), fopen(buf, "wb"), then [fu_cant], [fu_perror] or [fu_main]. *)
Theorem fu_ok : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gcl) (s : GSt) (lo : Z),
  genvW c s m [] sp tp lo ->
  fu_room lo (bv_unsigned sp - 1072) -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  49152 * Z.of_nat fuel <= POS_MAX ->
  a0 = wz STR_OUT ->
  implM usegs (mg_file_uncompress gops gfuel strerror fuel) s
    (fu_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_file_uncompress)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros Henv Hroom Hsp Hfc Hofl Herr Htid Hfuel Ha0.
  subst a0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Hroom as Hroom0. destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  pose proof Hst as (Hlo0 & _ & _).
  unfold implM. apply impl_from_evt.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 40%nat Hst.
  do 6 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => set (m1 := mm) in * end.
  set (sp0 := bv_unsigned sp) in *.
  replace (sp0 + -1072) with (sp0 - 1072) by lia.
  (* buf and junk, carved from the free stack *)
  destruct (stk_carve usegs m1 lo (sp0 + -40) (Z.to_nat 1024) Hst ltac:(lia)) as (STb & jb & FRb).
  replace (sp0 + -40 - Z.of_nat (Z.to_nat 1024)) with (sp0 - 1072 + 8) in STb, FRb by lia.
  destruct (stk_carve usegs m1 lo (sp0 - 1072 + 8) (Z.to_nat 8) STb ltac:(lia)) as (STj & jj & FRj).
  replace (sp0 - 1072 + 8 - Z.of_nat (Z.to_nat 8)) with (sp0 - 1072) in STj, FRj by lia.
  (* env at sp2 *)
  assert (MUt : munch ((lo, sp0) :: fp_of gaddr ([] : list (gptr * Z))) m m1).
  { apply (munch_weaken [(lo, sp0)]); [| exact MU]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c s m m1 [] sp (wz (sp0 - 1072)) tp lo Henv
                ltac:(rewrite unsigned_lit by lia; unfold sp0; lia) MUt WM Hmi) as Henv1.
  assert (Hlow : forall a, a < lo -> outside [(lo, sp0)] a) by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hofl1 : ofl_cells m1 0).
  { apply (ofl_cells_agree m m1 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hlow.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m m1 Herr). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hlow. lia. }
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m m1 Htid). apply (tid_agree_munch _ m m1 MU). intros a Ha. apply Hlow. unfold RATP in *. lia. }
  assert (Hfrm1 : gframeW c s s m m1 (wz sp0) FC_X0).
  { unfold sp0. rewrite Z_to_bv_bv_unsigned.
    apply (Lloc c s m m1 sp FC_X0 lo); [exact MU | exact WM | exists [], tp, lo; split; [exact Henv| lia]]. }
  assert (Hcells1 : fu_cells m1 (sp0 - 1072) s3 s2 s1 s0 ra).
  { split.
    - exists jj. replace (Z.to_nat 8) with 8%nat in FRj by reflexivity. exact FRj.
    - replace (sp0 - 1072 + 1032) with (sp0 + -40) by lia. exact FR. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 1072 + 8) [CB 1024 jb]) by (exists jb; exact FRb).
  clear STb STj FRb FRj FR Hst MUt.
  (* mv s0,a0; strlen(file): 27, no model step *)
  do 2 zstep. ileave.
  unfold mg_file_uncompress.
  apply (implM_insert (zlen OUT_NAME)).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (br_strlenW_u gr_csMg [] STR_OUT OUT_NAME) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv1.
    - split.
      + destruct ro_str_out as [Hro Hnz]. split; [| exact Hnz].
        apply (ro_bytes_at usegs m1 STR_OUT _ Hmi); [unfold STR_OUT; lia| vm_compute; discriminate| exact Hro].
      + split; [right; left; exact (proj1 ro_str_out)|]. split; [| reflexivity].
        exists (map (Z_to_bv 8) [105; 110; 118; 97; 108; 105]). split.
        * apply (ro_bytes_at usegs m1 _ _ Hmi); [vm_compute; discriminate| vm_compute; discriminate| exact ro_out_slack].
        * vm_compute. discriminate.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s1' ms' [Hpost Hleaf].
  unfold mret in Hleaf. cbn [tleaf] in Hleaf. injection Hleaf as Er Es. subst r s1'.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m2 & Ems & Hfc' & Henv2 & Hfr & Hkp & Ha0).
  subst ms' b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x20)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x20)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
  assert (Hsta : ofl_cells m2 0 /\ stderr_wfileE m2).
  { apply (statics_afterE _ _ _ m1 m2 _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl2 Herr2].
  assert (Htid2 : tid_cell m2).
  { apply (tid_cell_agree m1 m2 Htid1). apply (tid_agree_after _ _ _ m1 m2 _ _ Hfr). intros; exact I. }
  assert (Hfr0 : gframeW c s s m1 m2 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m1 [] (wz (sp0 - 1072)) tp lo s s m1 m2 (wz sp0) (wz (sp0 - 1072)) [] FC_X0);
      [exact Henv1 | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm1 Hfr0) as Hfrm2.
  assert (Hcells2 : fu_cells m2 (sp0 - 1072) s3 s2 s1 s0 ra).
  { destruct Hcells1 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf2 : exists jb, rw_cells usegs m2 (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf1 as [jb0 Hb]. exists jb0.
    apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  (* the name check: 27 + 3 < 1024, so bgeu is not taken *)
  replace (zlen OUT_NAME) with 27 by reflexivity.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep. first [if_lit | idtac].
  (* snprintf(buf, 1024, "%s", file): no model step *)
  do 7 zstep. ileave.
  apply (implM_insert (zlen OUT_NAME)).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HSN (sp0 - 1072 + 8) STR_OUT OUT_NAME s ltac:(vm_compute; discriminate)) as HR.
    unfold call_contract in HR. eapply HR.
    - exact Henv2.
    - split; [reflexivity|]. split; [exact Hbuf2|]. split; [rewrite unsigned_lit by lia; lia|]. split; [lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ro_str_out|].
      split; [exact ro_slack_out| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros r s1' ms' [Hpost Hleaf].
  unfold mret in Hleaf. cbn [tleaf] in Hleaf. injection Hleaf as Er Es. subst r s1'.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m3 & Ems & Hfc'' & Henv3 & Hfr' & Hkp' & (Ha0 & jn & Hname)).
  subst ms' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x4c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x4c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst3 : forall a, sp0 - 1072 <= a < sp0 - 1072 + 8 \/ sp0 - 40 <= a -> outside [(sp0 - 1072 + 8, sp0 - 1072 + 8 + 1024)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m3 0 /\ stderr_wfileE m3).
  { apply (statics_afterE _ _ _ m2 m3 _ _ _ Hfr'); try assumption; intros a Ha; unfold OFL_LOCK in *; cbn [outside];
      (split; [lia| exact I]). }
  destruct Hsta as [Hofl3 Herr3].
  assert (Htid3 : tid_cell m3).
  { apply (tid_cell_agree m2 m3 Htid2). apply (tid_agree_after _ _ _ m2 m3 _ _ Hfr'). intros a Ha. cbn [outside].
    unfold RATP in *. split; [lia| exact I]. }
  assert (Hfr0' : gframeW c s s m2 m3 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m2 [] (wz (sp0 - 1072)) tp lo s s m2 m3 (wz sp0) (wz (sp0 - 1072))
             [(sp0 - 1072 + 8, sp0 - 1072 + 8 + 1024)] FC_X0); [exact Henv2 | exact Hfr' | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm2 Hfr0') as Hfrm3.
  assert (Hcells3 : fu_cells m3 (sp0 - 1072) s3 s2 s1 s0 ra).
  { destruct Hcells2 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr' Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply Hst3. lia.
    - apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply Hst3. lia. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
  apply fu_buf_split in Hname.
  clear Hst3 Hfr0 Hfr0' Hfr Hfr' Hbuf1 Hbuf2 Hcells1 Hcells2.
  (* li a0,4; bltu s2,a0 (27 >= 4); strcmp(file + 24, ".gz"): no model step *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. first [if_lit | idtac].
  (* UBSan's four checks on `file + len`, all literal: add; bltu a0,s0; beqz s0; beqz a0; li a1,4; bltu a0,a1 *)
  zstep. zstep. first [if_lit | idtac]. zstep. first [if_lit | idtac]. zstep. first [if_lit | idtac].
  zstep. zstep. first [if_lit | idtac].
  do 4 zstep. ileave.
  apply (implM_insert tt).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HSC (STR_OUT + 24) STR_DOTGZ (str ".gz") (str ".gz") s) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv3.
    - split; [reflexivity|]. split; [exact ro_str_out24|].
      split; [first [reflexivity | (apply bv_eq; vm_compute; reflexivity)]|]. split; [exact ro_str_dotgz|].
      split; [reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|].
      split; vm_compute; discriminate.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc''. }
  intros [] s1' ms' [Hpost Hleaf].
  assert (Es : s = s1') by (unfold mret in Hleaf; cbn [tleaf] in Hleaf; congruence). subst s1'.
  destruct Hpost as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & fc3
                     & m4 & Ems & Hfc3 & Henv4 & Hfr & Hkp4 & (k & Ea0 & Hk)).
  subst ms'.
  assert (Ek : k = 0) by (apply Hk; reflexivity). subst k d0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x7c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x7c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after strcmp *)
  assert (Hsta : ofl_cells m4 0 /\ stderr_wfileE m4).
  { apply (statics_afterE _ _ _ m3 m4 _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl4 Herr4].
  assert (Htid4 : tid_cell m4).
  { apply (tid_cell_agree m3 m4 Htid3). apply (tid_agree_after _ _ _ m3 m4 _ _ Hfr). intros; exact I. }
  assert (Hfr0 : gframeW c s s m3 m4 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m3 [] (wz (sp0 - 1072)) tp lo s s m3 m4 (wz sp0) (wz (sp0 - 1072)) [] FC_X0);
      [exact Henv3 | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm3 Hfr0) as Hfrm4.
  destruct Hcells3 as ((j3 & Hj3) & Hsv3).
  apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr) in Hj3; [| rewrite unsigned_lit by lia; lia| intros; exact I].
  apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr) in Hsv3; [| rewrite unsigned_lit by lia; lia| intros; exact I].
  apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr) in Hname; [| rewrite unsigned_lit by lia; lia| intros; exact I].
  pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
  clear Hfr Hfr0 Hmi3 Hleaf Hk Hkp Hkp' Hkp4 Hofl3 Herr3 Htid3 Hfrm3 Hmi2 Hofl2 Herr2 Htid2 Hfrm2.
  (* beqz a0 (strcmp gave 0) to 0x16ccc: add s3,sp,8; add s2,s3,s2; sb zero,-3(s2) *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac].
  pose proof (munch_refl [(sp0 - 1072 + 8, sp0 - 1072 + 8 + 1024)] m4) as MU4. pose proof (wmono_refl usegs m4) as WM4.
  (* MU: addi a0,s2,-3; addi s2,sp,8; not a1,s2; bltu a1,a0 (UBSan's wrap check on buf + len - 3, never taken:
     a rewrite, since if_lit would vm_compute a condition over sp0); add a0,s2,a0; sb zero,0(a0) *)
  zstep. zstep. zstep. zstep.
  rewrite (ubchk_lxor_ltu (sp0 - 1072 + 8) 24) by lia.
  change (if false then wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x194)%Z) else wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x128)%Z)) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0x128)%Z)).
  zstep. zstep.
  (* the zero register's byte reaches the stepper as le1 (wz 0): restate it as a cell's (GzOpenP's zfix) *)
  change (le1 (wz 0)) with [Z_to_bv 8 0]. mem_after_store.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ m5 _) => idtac end.
  (* buf[24] = 0: a write of the caller's own frame *)
  assert (Hcl : gclientW c s (wz (sp0 - 1072)) (sp0 - 1072 + 8) 1024).
  { split; [left; rewrite unsigned_lit by lia; lia|]. unfold loc_away, LOCALE_CELL, RATP. lia. }
  destruct (Lcw c s m4 m5 [] (wz (sp0 - 1072)) tp lo (sp0 - 1072 + 8) 1024 Henv4 Hcl MU4 WM4 Hmi4) as [Henv5 Hfr5].
  assert (Hfr0 : gframeW c s s m4 m5 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m4 [] (wz (sp0 - 1072)) tp lo s s m4 m5 (wz sp0) (wz (sp0 - 1072))
             [(sp0 - 1072 + 8, sp0 - 1072 + 8 + 1024)] FC_X0); [exact Henv4 | exact Hfr5 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm4 Hfr0) as Hfrm5.
  assert (Hofl5 : ofl_cells m5 0).
  { apply (ofl_cells_agree m4 m5 _ Hofl4). apply (agree_of_munch _ _ _ _ _ MU4). intros a Ha. cbn [outside].
    unfold OFL_LOCK in Ha. split; [lia| exact I]. }
  assert (Herr5 : stderr_wfileE m5).
  { apply (stderr_wfileE_agree m4 m5 Herr4). apply (agree_of_munch _ _ _ _ _ MU4). intros a Ha. cbn [outside].
    split; [lia| exact I]. }
  assert (Htid5 : tid_cell m5).
  { apply (tid_cell_agree m4 m5 Htid4). apply (tid_agree_munch _ m4 m5 MU4). intros a Ha. cbn [outside].
    unfold RATP in *. split; [lia| exact I]. }
  assert (Hcells5 : fu_cells m5 (sp0 - 1072) s3 s2 s1 s0 ra) by (split; [exists j3; exact Hj3| exact Hsv3]).
  clear MU4 WM4 Hcl Hfr5 Hfr0 Hofl4 Herr4 Htid4 Hfrm4 Hj3 Hsv3.
  (* mv s1,s0; j 0x16c6c; auipc a0; add a1,a0,-1243; mv a0,s1; gzopen(file, "rb") *)
  do 6 zstep. ileave.
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HGO OUT_NAME [114; 98] STR_OUT STR_RB ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
      as HR.
    unfold call_contract in HR. eapply HR.
    - exact Henv5.
    - split; [destruct ro_str_out as [Hro Hnz]; split; [| exact Hnz];
              apply (ro_bytes_at usegs m5 STR_OUT _ Hmi4); [unfold STR_OUT; lia| vm_compute; discriminate| exact Hro]|].
      split; [exact (proj1 ro_str_out)|].
      split; [exists (map (Z_to_bv 8) [105; 110; 118; 97; 108; 105]);
              split; [apply (ro_bytes_at usegs m5 _ _ Hmi4); [vm_compute; discriminate| vm_compute; discriminate
                                                               | exact ro_out_slack]|];
              split; [exact ro_out_slack| vm_compute; discriminate]|].
      split; [destruct ro_str_rb as [Hro Hnz]; split; [| exact Hnz];
              apply (ro_bytes_at usegs m5 STR_RB _ Hmi4); [unfold STR_RB; lia| vm_compute; discriminate| exact Hro]|].
      split; [exact (proj1 ro_str_rb)|].
      split; reflexivity.
    - rewrite unsigned_lit by lia. first [lia | (vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzopen) in *; lia)].
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc3. }
  intros out st5 ms' [Hpost Hleaf].
  destruct Hpost as (x0 & x1 & x2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & x3 & x4 & x5 & x6 & F4 & fc4
                     & m6 & Ems & Hfc4 & Henv6 & Hfr' & Hkp6 & (file & Hgzf & Ha0'' & Hopen & Hapi)).
  subst ms' f0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xc8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xc8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after gzopen *)
  assert (Hsta : ofl_cells m6 0 /\ stderr_wfileE m6).
  { apply (statics_afterE _ _ _ m5 m6 _ _ _ Hfr'); try assumption; intros; exact I. }
  destruct Hsta as [Hofl6 Herr6].
  assert (Htid6 : tid_cell m6).
  { apply (tid_cell_agree m5 m6 Htid5). apply (tid_agree_after _ _ _ m5 m6 _ _ Hfr'). intros; exact I. }
  assert (Hfr0' : gframeW c s st5 m5 m6 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m5 [] (wz (sp0 - 1072)) tp lo s st5 m5 m6 (wz sp0) (wz (sp0 - 1072)) [] FC_X0);
      [exact Henv5 | exact Hfr' | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm5 Hfr0') as Hfrm6.
  assert (Hcells6 : fu_cells m6 (sp0 - 1072) s3 s2 s1 s0 ra).
  { destruct Hcells5 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m5 m6 _ _ _ _ Hfr' Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m5 m6 _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  apply (rw_cells_after _ _ _ m5 m6 _ _ _ _ Hfr') in Hname; [| rewrite unsigned_lit by lia; lia| intros; exact I].
  assert (Hbuf6 : exists jb, rw_cells usegs m6 (sp0 - 1072 + 8) [CB 1024 jb])
    by (eexists; exact (rw_cells_one _ _ _ Hname)).
  destruct (fu_in_name m6 (sp0 - 1072 + 8) jn _ Hname eq_refl) as (Hin_b6 & Hsl6).
  destruct out as [g|].
  2: { (* NULL: beqz a0 to the "can't gzopen" line *)
    destruct Hgzf as [Hfile _]. cbn [gzf_rel] in Hfile. subst file.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave. cbv_concl_beta_iota.
    cbn [owned] in Henv6.
    eapply (fu_cant c s st5 m m6 sp0 lo []); try eassumption.
    unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv. }
  (* a read handle: its mode, its fd on a held file, an empty [in], room by fuel *)
  pose proof Hgzf as [Hrel Hok]. destruct (Hok g eq_refl) as (Hgok & Hfile & Hfile2). unfold GZ_STATE_SIZE in Hfile2.
  destruct (parse_mode [114; 98] mode0) as [pm|] eqn:Hpm.
  2: { exfalso. vm_compute in Hpm. discriminate Hpm. }
  pose proof (gzopen_leaf vsnprintf OUT_NAME [114; 98] s st5 g pm Hleaf Hpm) as Hgm.
  assert (Hpmm : pm_mode pm = GZ_READ) by (vm_compute in Hpm; injection Hpm as <-; vm_compute; reflexivity).
  rewrite Hpmm in Hgm. replace (GZ_READ =? GZ_APPEND) with false in Hgm by (vm_compute; reflexivity).
  pose proof (gzopen_rd_leafMg _ _ _ _ _ _ _ _ _ _ _ OUT_NAME [114; 98] s (Some g) st5 Hleaf) as Hrd.
  pose proof (gzopen_in_leafMg _ _ _ _ _ _ _ _ _ _ _ OUT_NAME [114; 98] s (Some g) st5 Hleaf) as Hin.
  assert (HapiG : api_okG (Some g)).
  { apply api_okG_of; [exact Hapi| intros g0 E; exact (proj1 (Hok g0 E))| intros g0 E; rewrite (Hin g0 E); constructor]. }
  assert (Hgr : gz_room (Some g) (49152 * Z.of_nat fuel)).
  { intros g0 E. injection E as <-. destruct Hopen as [_ Ho]. destruct (Ho g eq_refl) as [Hu _].
    unfold gz_used in Hu. lia. }
  (* beqz a0 not taken; mv s2,a0; auipc a0; add a1,a0,-1852; mv a0,s3; fopen(buf, "wb") *)
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 file) by lia.
  replace (file =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota.
  do 5 zstep. ileave.
  unfold mg_fopen_at.
  eapply implM_bind.
  { pose proof (HFO IN_NAME (sp0 - 1072 + 8) st5 ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv6.
    - split; [reflexivity|]. split; [exact Hin_b6|]. split; [exact (proj2 ro_str_in)|]. split; [exact Hsl6|].
      split; [rewrite unsigned_lit by lia; lia|]. split; [reflexivity|]. split; [reflexivity| exact Hofl6].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc4. }
  intros o st6 ms' Hpost.
  destruct Hpost as (y0 & y1 & y2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & y3 & y4 & y5 & y6 & F5 & fc5
                     & m7 & Ems & Hfc5 & Henv7 & Hfr'' & Hkp7 & HR').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xe0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_uncompress + 0xe0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv7. cbv beta iota in Henv7.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr'') as Hfr1''.
  (* the world after fopen *)
  assert (Hst7 : forall a, lo <= a -> outside (OFL_IV ++ ERRNO_IV) a)
    by (intros a Ha; unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO; cbn [outside app]; repeat split; lia).
  assert (Herr7 : stderr_wfileE m7).
  { apply (stderr_wfileE_agree m6 m7 Herr6). apply (agree_gframeW _ _ _ m6 m7 _ _ _ _ Hfr1''); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app].
    repeat split; lia. }
  assert (Htid7 : tid_cell m7).
  { apply (tid_cell_agree m6 m7 Htid6). apply (tid_agree_after _ _ _ m6 m7 _ _ Hfr1''). intros a Ha.
    unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RATP in *. cbn [outside app]. repeat split; lia. }
  assert (Hfr0'' : gframeW c st5 st6 m6 m7 (wz sp0) FC_X0).
  { apply (gframeW_upE c st5 m6 (owned' (Some g)) (wz (sp0 - 1072)) tp lo st5 st6 m6 m7 (wz sp0) (wz (sp0 - 1072))
             (OFL_IV ++ ERRNO_IV) FC_X0); [exact Henv6 | exact Hfr1'' | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm6 Hfr0'') as Hfrm7.
  assert (Hcells7 : fu_cells m7 (sp0 - 1072) s3 s2 s1 s0 ra).
  { destruct Hcells6 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m6 m7 _ _ _ _ Hfr1'' Hj);
        [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst7. lia.
    - apply (rw_cells_after _ _ _ m6 m7 _ _ _ _ Hfr1'' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst7. lia. }
  assert (Hbuf7 : exists jb, rw_cells usegs m7 (sp0 - 1072 + 8) [CB 1024 jb]).
  { destruct Hbuf6 as [jb0 Hb]. exists jb0.
    apply (rw_cells_after _ _ _ m6 m7 _ _ _ _ Hfr1'' Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst7. lia. }
  pose proof (proj2 (proj1 (gframeW_gframe _ _ _ _ _ _ _) Hfr1'')) as Hrk.
  (* the read handle survives fopen (either way) *)
  assert (Hgzf7 : gzf' st6 m7 file (Some g)).
  { assert (Hk : keeps usegs (fp_of gaddr (owned' (Some g))) m6 m7).
    { apply (keeps_add_gframeW (owned' (Some g)) c st5 st6 m6 m7 (wz (sp0 - 1072)) (OFL_IV ++ ERRNO_IV) Hfr'').
      intros a Ha. destruct (genvW_fp _ _ _ _ _ _ _ a Henv6 Ha) as [A1 A2].
      unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app]. repeat split; lia. }
    apply (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law st5 st6 m6 m7 file g Hgzf (proj1 (Hapi g eq_refl))).
    apply (keeps_incl usegs _ _ m6 m7 Hk). apply incl_refl. }
  assert (Hrd7 : rd_okG rd_file (Some g) st6) by (intros g0 E Hm; apply Hrk; apply Hrd; assumption).
  destruct o as [out|e].
  2: { (* NULL: beqz a0 to perror(file), then gzclose(in) (0003 r2) *)
    destruct HR' as (Ha0' & Hen & Hofl7). subst h0.
    rewrite app_nil_l in Henv7.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave. cbv_concl_beta_iota.
    eapply (fu_perror e g file c s st6 m m7 sp0 lo []); try eassumption.
    unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv. }
  (* a write FILE: gz_uncompress, unlink, 0 *)
  destruct HR' as (Ha0' & Hwr & Hmb & Hfd & Hrb & Hofl7 & Hal & lk & Hlk01 & Hwf). subst h0.
  pose proof (Lperm _ _ _ _ _ _ _ _ (Permutation_app_comm _ _) Henv7) as Henv7'.
  assert (Hlk : lock_okH m7 (wz RATP) (mf_addr out) lk) by exact (lock_okH_of m7 (mf_addr out) lk Hlk01 Hal Htid7).
  assert (Hwf' : wfile_st m7 (mf_addr out) (mf_fd out) lk (mf_buf out)) by (rewrite Hmb; exact Hwf).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr out) FILE_BLOCK Henv7' ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr out)) with (mf_addr out) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 (mf_addr out)) by lia.
  replace (mf_addr out =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota. ileave.
  apply (fu_main fuel out lk g file c s st6 m m7 sp0 lo []); try assumption.
  unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv.
Qed.

End Fu.
