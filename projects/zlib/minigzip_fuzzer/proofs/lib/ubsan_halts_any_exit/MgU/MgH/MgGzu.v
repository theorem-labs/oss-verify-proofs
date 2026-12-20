(** * MgH.MgGzu — minigzip S2 (       ): gz_uncompress (0x16938) refines [mg_gz_uncompress].
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)

    The frame (49216 bytes below the entry sp0, sp2 = sp0 - 49216): the five saves at sp0 - 40 .. sp0, err at
    sp2 + 20, buf (BUFLENW = 49152) at sp2 + 24; the prologue probes 11 pages ([MgProbe]).  The loop at 0x16980
    ([gzu_loop]) runs gzread / fwrite with the harness's blocks split per call (MgEnvKit's [genvW_split]): the
    FILE block is the client's at gzread / gzerror, the handle's blocks the client's at fwrite / error.  Its exit
    at 0x16a00 is [gzu_exit].  The callees: S1's gzread / gzerror / gzclose (read arm) and MgCallees' fwrite /
    fclose / error, the last three as Section hypotheses until their bridges land. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzRead GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgProbe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzErrMgE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzClose GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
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

Section Gzu.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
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
Variable stk_fprintf : Z.
Variable lk : Z.
Hypothesis HFW : mgc_fwriteL.
Hypothesis HER : mgc_errorS stk_fprintf.
Hypothesis HFC : mgc_fclose_wL.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation gzf' := (gzf usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).
Local Notation owned' := (owned gr_dblocks gr_iblocks).

(**        's msg_short (route (a'), TL 17:19Z), named here until it lands in the read handle's [api_okG]. *)
Hypothesis HMSr : forall g : G, api_okG (Some g) -> g_mode g = GZ_READ -> msg_okZ g.

(** What gz_uncompress may change of its caller's kept memory: stderr's FILE and the open-file list head. *)
Definition GZU_X0 : list (Z * Z) := MG_STDERR_IV ++ [(OFL_HEAD, OFL_HEAD + 8)].

(** The stack the loop's callees need below sp2.
    zlib 1.4 (      , 2026-11-12): gzread's budget is 9520 (1.3.1: 9472): 1.4's frames are gzread 48 (32),
    gz_read 112 (96), gz_fetch 48, gz_decomp 96 over inflate's 9216 (GzH/GzStackTable at gr_csMg / gr_xs).
    MU (      , 2026-11-12): MgU/GzH/GzStackTableMU's gzread row is the plain row + 16, so 9536 here (1.3.1: 9488). *)
Definition gzu_room (lo sp2 : Z) : Prop :=
  lo <= sp2 - 9536 /\ lo <= sp2 - FWRITE_STACK /\ lo <= sp2 - stk_fprintf /\ lo <= sp2 - FCLOSE_STACK
  /\ lo <= sp2 - 8640.

(** The frame's cells: junk, err, buf, the five saves (s3 s2 s1 s0 ra at entry). *)
Definition gzu_cells (m : mem) (sp2 : Z) (r3 r2 r1 r0 rr : word) : Prop :=
  (exists j : list byte, rw_cells usegs m sp2 [CB 20 j])
  /\ (exists v : word, rw_cells usegs m (sp2 + 20) [C4 v])
  /\ (exists bs : list byte, Z.of_nat (length bs) = 49152 /\ u8arr usegs m (sp2 + 24) bs)
  /\ rw_cells usegs m (sp2 + 49176) [C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].

(** The loop's world: the env at sp2 owning the handle's and the FILE's blocks, the handle, the FILE, the
    open-file list, stderr, and the frame from the entry ([si], [mi]) at sp0. *)
Definition gzu_inv (c : gcl) (si s : GSt) (mi m : mem) (f : option G) (file : Z) (out : mfile) (sp0 lo : Z)
    (tp : word) : Prop :=
  genvW c s m (owned' f ++ mf_blk out) (wz (sp0 - 49216)) tp lo
  /\ gzf' s m file f /\ api_okG f /\ rd_okG rd_file f s /\ (forall g, f = Some g -> g_mode g = GZ_READ) /\ f <> None
  /\ wfile_st m (mf_addr out) (mf_fd out) lk (mf_buf out) /\ lock_okH m (wz RATP) (mf_addr out) lk
  /\ ofl_cells m (mf_addr out) /\ stderr_wfileE m
  /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** The loop's exit at 0x16a00. *)
Definition gzu_exit (c : gcl) (si : GSt) (mi : mem) (file : Z) (out0 : mfile) (sp0 lo : Z)
    (gp tp s4 s5 s6 s7 s8 s9 s10 s11 r3 r2 r1 r0 rr : word)
    : option G * mfile -> GSt -> machine_state -> Prop :=
  fun r s ms => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                       (fc : bv 32) (m : mem),
    ms = MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) (wz (mf_addr out0)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xc8)%Z)) fc None m (seg_rom usegs)
    /\ frm0 fc /\ snd r = mf_with_buf (mf_buf (snd r)) out0
    /\ gzu_inv c si s mi m (fst r) file (snd r) sp0 lo tp /\ gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr.

Lemma gz_room_le : forall (f : option G) k k', gz_room f k -> k' <= k -> gz_room f k'.
Proof. intros f k k' H Hk g E. specialize (H g E). lia. Qed.

(** The literal messages in rodata. *)
Fixpoint ro_chk (a : Z) (bs : list byte) : bool :=
  match bs with
  | [] => true
  | b :: bs' => match seg_rom usegs (wa a) with
               | Some b' => (bv_unsigned b' =? bv_unsigned b) && ro_addr usegs (wa a) && ro_chk (a + 1) bs'
               | None => false
               end
  end.

Lemma ro_chk_ok : forall bs a, ro_chk a bs = true -> ro_bytes usegs a bs.
Proof.
  induction bs as [|b bs IH]; intros a H; cbn [ro_chk ro_bytes] in *; [exact I|].
  destruct (seg_rom usegs (wa a)) as [b'|] eqn:E; [| discriminate].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1.
  split; [split; [rewrite E; f_equal; apply bv_eq; exact H1| exact H2] | apply IH; exact H3].
Qed.

Lemma ro_msg_gzclose : ro_bytes usegs MSG_GZCLOSE (to_bytes (str "failed gzclose" ++ [0])).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

Lemma ro_msg_fclose : ro_bytes usegs MSG_FCLOSE (to_bytes (str "failed fclose" ++ [0])).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

Lemma msg_lit_at : forall m A bs, mem_inv usegs m -> ro_bytes usegs A (to_bytes (bs ++ [0])) -> 0 <= A ->
  A + zlen (bs ++ [0]) <= 2 ^ 64 -> msg_at m (Some bs) (wz A).
Proof.
  intros m A bs Hmi Hro H0 H1. exists A. split; [reflexivity|].
  apply ro_bytes_at; try assumption. unfold to_bytes. rewrite length_map. unfold zlen in *. lia.
Qed.

(** [n] image bytes from [a] (0 where the image has none). *)
Fixpoint rom_take (a : Z) (n : nat) : list byte :=
  match n with
  | O => []
  | S n' => match seg_rom usegs (wa a) with Some b => b | None => Z_to_bv 8 0 end :: rom_take (a + 1) n'
  end.

Lemma rom_take_length : forall n a, length (rom_take a n) = n.
Proof. induction n as [|n IH]; intros a; [reflexivity|]. cbn [rom_take length]. rewrite IH. reflexivity. Qed.

(** A rodata message for error()'s strengthened shape ([msg_atS]), its slack read off the image. *)
Lemma msg_lit_atS : forall (m : mem) (q stk A : Z) (bs : list Z) (k : nat),
  mem_inv usegs m -> ro_bytes usegs A (to_bytes (bs ++ [0]) ++ rom_take (A + zlen bs + 1) k) ->
  Forall (fun c => 0 < c < 256) bs -> zlen bs < 2 ^ 24 -> (- (A + zlen bs + 1)) mod 8 <= Z.of_nat k ->
  0 < A -> A + zlen bs + 1 + Z.of_nat k <= (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) -> (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= q - stk ->
  msg_atS m q stk (Some bs) (wz A).
Proof.
  intros m q stk A bs k Hmi Hro Hnz Hl Hpad HA Hend Hq.
  unfold msg_atS. rewrite (cstr_nonzero bs Hnz).
  pose proof (rom_take_length k (A + zlen bs + 1)) as Lk.
  exists A, (rom_take (A + zlen bs + 1) k). rewrite Lk.
  split; [reflexivity|].
  split.
  { apply (ro_bytes_at usegs m A _ Hmi); [lia| | exact Hro].
    rewrite length_app, Lk. unfold to_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen in *. lia. }
  split; [exact Hnz|]. split; [exact Hl|]. split; [exact Hpad|]. split; [exact HA|].
  split; [left; lia| left; lia].
Qed.

Lemma msg_gzclose_atS : forall (m : mem) (q stk : Z), mem_inv usegs m -> (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= q - stk ->
  msg_atS m q stk (Some (str "failed gzclose")) (wz MSG_GZCLOSE).
Proof.
  intros m q stk Hmi Hq. apply (msg_lit_atS m q stk MSG_GZCLOSE _ 7); [exact Hmi | | | | | | | exact Hq].
  - apply ro_chk_ok. vm_compute. reflexivity.
  - apply Forall_forall. intros x Hx. vm_compute in Hx. repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - unfold MSG_GZCLOSE. lia.
  - vm_compute. discriminate.
Qed.

Lemma msg_fclose_atS : forall (m : mem) (q stk : Z), mem_inv usegs m -> (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= q - stk ->
  msg_atS m q stk (Some (str "failed fclose")) (wz MSG_FCLOSE).
Proof.
  intros m q stk Hmi Hq. apply (msg_lit_atS m q stk MSG_FCLOSE _ 7); [exact Hmi | | | | | | | exact Hq].
  - apply ro_chk_ok. vm_compute. reflexivity.
  - apply Forall_forall. intros x Hx. vm_compute in Hx. repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - unfold MSG_FCLOSE. lia.
  - vm_compute. discriminate.
Qed.

(** gzerror's message (       's [errmsg_at] post) in error()'s strengthened shape: the two rodata literals
    ("out of memory", ""), or the handle's own message block, whose slack [g_owned_slack_lo] gives below lo. The
    message's length and values are [msg_okZ]. *)
Lemma gzerr_msg_atS : forall (c : gcl) (s : GSt) (m : mem) (sp tp : word) (lo q stk : Z) (g : G) (a0 : word),
  genvW c s m (owned' (Some g)) sp tp lo -> msg_okZ g -> lo <= q - stk ->
  match fst (GzLib.gzerror (Some g)) with
  | None => a0 = wz 0
  | Some bs => a0 = wz (errmsg_at gaddr (Some g)) /\ bytes_at usegs m (errmsg_at gaddr (Some g)) (gz_bytes (bs ++ [0]))
  end ->
  msg_atS m q stk (fst (GzLib.gzerror (Some g))) a0.
Proof.
  intros c s m sp tp lo q stk g a0 Henv Hok Hq H.
  pose proof gW_env_laws as (Lmi & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  unfold GzLib.gzerror in H |- *. cbv beta iota in H |- *.
  destruct (not_rw g); cbv iota in H |- *; cbn [fst] in H |- *; [exact H|].
  unfold errmsg_at in H. cbv beta iota in H.
  destruct (g_err g =? Z_MEM_ERROR); cbv iota in H |- *.
  - destruct H as [-> _]. apply (msg_lit_atS m q stk (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z) _ 7); [exact Hmi | | | | | | | lia].
    + apply ro_chk_ok. vm_compute. reflexivity.
    + apply Forall_forall. intros x Hx. vm_compute in Hx. repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx.
    + vm_compute. reflexivity.
    + vm_compute. discriminate.
    + lia.
    + vm_compute. discriminate.
  - destruct (g_msg g) as [[p bs]|] eqn:Hm; cbv iota in H |- *.
    + destruct H as [-> Hb]. destruct (Hok p bs Hm) as [Hl Hnz].
      assert (Hin : In (p, zlen bs + 1) (owned' (Some g))).
      { cbn [owned]. unfold gz_allocs. right. exact (GzFrame.in_owned_msg gr_dblocks gr_iblocks g p bs Hm). }
      destruct (genvW_blk _ _ _ _ _ _ _ p (zlen bs + 1) Henv Hin) as (HP0 & _ & HPlo).
      destruct (genvW_blk_img _ _ _ _ _ _ _ p (zlen bs + 1) Henv Hin) as [HPi|HPi].
      all: pose proof Henv as Henv0; apply genvW_genv in Henv0; destruct Henv0 as [E _].
      all: pose proof (g_owned_slack_lo _ _ _ _ _ _ _ E) as Hsl; rewrite Forall_forall in Hsl.
      all: destruct (Hsl _ (GzFrame.in_fp gaddr _ _ Hin)) as (sl & Hsb & Hpad & Hslo); cbn [fst snd] in Hsb, Hpad, Hslo.
      all: set (e := gaddr p + (zlen bs + 1)) in *.
      all: set (k := Z.to_nat ((- e) mod 8)).
      all: assert (Hk : (k <= length sl)%nat) by (unfold k; lia).
      all: assert (Hsb' : bytes_at usegs m e (firstn k sl))
             by (rewrite <- (firstn_skipn k sl) in Hsb; apply bytes_at_app in Hsb; exact (proj1 Hsb)).
      all: assert (Lk : length (firstn k sl) = k) by (rewrite length_firstn; lia).
      all: assert (K8 : 0 <= (- e) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
      all: unfold msg_atS; rewrite (cstr_nonzero bs Hnz); exists (gaddr p), (firstn k sl); rewrite Lk.
      all: split; [reflexivity|].
      all: split; [ apply (proj2 (bytes_at_app _ _ _ _ _)); split;
                    [ exact Hb
                    | replace (gaddr p + Z.of_nat (length (to_bytes (bs ++ [0])))) with e
                        by (unfold e, to_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia);
                      exact Hsb' ] |].
      all: split; [exact Hnz|]. all: split; [unfold zlen in *; lia|].
      all: split; [replace (gaddr p + zlen bs + 1) with e by (unfold e; lia); unfold k; lia|].
      all: split; [lia|].
      all: split; [left; unfold e, k in *; lia|].
      * left. unfold e, k in *. lia.
      * right. unfold e, k in *. lia.
    + destruct H as [-> _]. apply (msg_lit_atS m q stk (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x16a)%Z) _ 7); [exact Hmi | | | | | | | lia].
      * apply ro_chk_ok. vm_compute. reflexivity.
      * apply Forall_nil.
      * vm_compute. reflexivity.
      * vm_compute. discriminate.
      * lia.
      * vm_compute. discriminate.
Qed.

(** error(s2) at 0x169e0 (the message in s2), then the loop's exit at 0x16a00. *)
Lemma gzu_err : forall (msg : option (list Z)) (fin : option G) (c : gcl) (si s : GSt) (mi m : mem) (file : Z)
    (out0 out : mfile) (sp0 lo : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  out = mf_with_buf (mf_buf out) out0 -> sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c ->
  gzu_inv c si s mi m fin file out sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  msg_atS m (sp0 - 49216) stk_fprintf msg s2 ->
  implM usegs (mbind (mg_error msg) (fun _ => mret (fin, out))) s
    (gzu_exit c si mi file out0 sp0 lo gp tp s4 s5 s6 s7 s8 s9 s10 s11 r3 r2 r1 r0 rr)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) (wz (mf_addr out0)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xa8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros msg fin c si s mi m file out0 out sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 r3 r2 r1 r0 rr F fc Eout Hsp Hroom HB Hinv Hcells Hfc Hmsg.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hgzf & Hapi & Hrd & Hmd & Hnn & Hwf & Hlk & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  remember (sp0 - 49216) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  set (O2 := owned' fin ++ mf_blk out) in *.
  unfold implM. apply impl_from_evt.
  do 8 zstep. ileave.
  eapply implM_bind.
  { pose proof (HER msg s) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. rewrite unsigned_lit by lia. exact Hmsg.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros u s' ms' Hpost.
  destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr' & Hrk).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xc8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xc8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply implM_ret. apply evt_done.
  (* the world after error() *)
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp2 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m O2 (wz sp2) tp lo s s' m m' (wz sp0) (wz sp2) MG_STDERR_IV GZU_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  destruct fin as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hgzf' : gzf' s' m' file (Some g)).
  { assert (Hk : keeps usegs (fp_of gaddr O2) m m').
    { apply (keeps_add_gframeW O2 c s s' m m' (wz sp2) MG_STDERR_IV Hfr).
      intros a Ha. destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha) as [A1 A2].
      unfold MG_STDERR_IV. cbn [outside]. split; [lia| exact I]. }
    apply (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s' m m' file g Hgzf (proj1 (Hapi g eq_refl))).
    apply (keeps_incl usegs _ _ m m' Hk). unfold O2. rewrite fp_of_app. apply incl_appl. apply incl_refl. }
  assert (Hwf' : wfile_st m' (mf_addr out) (mf_fd out) lk (mf_buf out)).
  { apply (wfile_st_agree m m' _ _ _ _ Hwf).
    destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr out) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
      as (HF0 & _ & HFlo).
    pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr out) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
      as HFimg.
    change (gaddr (mf_ptr out)) with (mf_addr out) in *. unfold FILE_BLOCK in *.
    apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia| lia|].
    intros a Ha. split.
    - apply (gkept_add O2 c _ (mf_ptr out) FILE_BLOCK a); [apply in_or_app; right; left; reflexivity| exact Ha].
    - unfold MG_STDERR_IV. cbn [outside]. split; [lia| exact I]. }
  assert (Hlk' : lock_okH m' (wz RATP) (mf_addr out) lk).
  { apply (lock_okH_after _ _ _ m m' _ _ _ _ Hfr1); [| exact Hlk]. intros a Ha. unfold MG_STDERR_IV, RATP in *. cbn [outside].
    split; [lia| exact I]. }
  assert (Hofl' : ofl_cells m' (mf_addr out)).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hrd' : rd_okG rd_file (Some g) s') by (intros g0 E Hm; apply Hrk; apply Hrd; assumption).
  subst sp2. unfold gzu_exit.
  do 21 eexists. split; [reflexivity|]. split; [exact Hfc'|]. split; [exact Eout|]. split.
  - split; [exact Henv'|]. split; [exact Hgzf'|]. split; [exact Hapi|]. split; [exact Hrd'|]. split; [exact Hmd|].
    split; [discriminate|]. split; [exact Hwf'|]. split; [exact Hlk'|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm'].
  - split; [| split; [| split]].
    + destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    + destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    + destruct Hbuf as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      apply (u8arr_after _ _ _ m m' _ _ _ _ Hfr1 Hbs); [rewrite unsigned_lit by lia; lia| lia|].
      intros a Ha. apply Hst. lia.
    + apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
Qed.

Lemma gzu_loop : forall (fuel : nat) (c : gcl) (si s : GSt) (mi m : mem) (f : option G) (file : Z)
    (out0 out : mfile) (sp0 lo : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  out = mf_with_buf (mf_buf out) out0 -> mf_wr out0 = true -> 3 <= mf_fd out0 < 2 ^ 31 ->
  sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c ->
  49152 * Z.of_nat fuel <= POS_MAX -> gz_room f (49152 * Z.of_nat fuel) ->
  gzu_inv c si s mi m f file out sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  implM usegs (mg_uncompress_loop gops gfuel fuel f out) s
    (gzu_exit c si mi file out0 sp0 lo gp tp s4 s5 s6 s7 s8 s9 s10 s11 r3 r2 r1 r0 rr)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) (wz (mf_addr out0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz MSG_FWRITE) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x48)%Z)) fc None m (seg_rom usegs)).
Proof.
  induction fuel as [|fuel IH]; intros c si s mi m f file out0 out sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r3 r2 r1 r0 rr F fc Eout Hwr Hfd Hsp Hroom HB Hpm Hgr Hinv Hcells Hfc.
  { cbn [mg_uncompress_loop]. apply implM_unr. }
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hgzf & Hapi & Hrd & Hmd & Hnn & Hwf & Hlk & Hofl & Herr & Hfrm).
  pose proof Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  remember (sp0 - 49216) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hmf : mf_addr out = mf_addr out0) by (rewrite Eout; reflexivity).
  assert (Hmfd : mf_fd out = mf_fd out0) by (rewrite Eout; reflexivity).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr out) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr out)) with (mf_addr out) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  unfold implM. apply impl_from_evt.
  (* gzread(in, buf, BUFLENW) *)
  zstep. zstep. zstep. zstep. ileave.
  cbn [mg_uncompress_loop]. eapply implM_bind.
  { apply implM_reach.
    pose proof (grM_gzread vsnprintf gfuel f file (sp2 + 24) 49152 ltac:(lia) Hapi
                  (gz_room_le f _ 49152 Hgr ltac:(lia)) ltac:(right; lia)) as HR.
    unfold gz_contract, call_contract in HR.
    eapply HR.
    - apply genvW_split. exact Henv.
    - split; [split; [exact Hgzf| reflexivity]|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| exact Hrd].
      split; [lia|]. split; [lia|]. split.
      + split; [left; rewrite unsigned_lit by lia; unfold cl_add; cbn [cl_B]; lia|].
        unfold loc_away, LOCALE_CELL, RATP. lia.
      + exact Hbuf.
    - rewrite unsigned_lit by lia. vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzread). lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [[f' len] bs] s' ms' [Hpost Hleaf].
  apply gzread_leaf in Hleaf. cbn [fst snd] in Hleaf.
  destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & HR').
  subst ms'. destruct HR' as ((Hrf & Hrng & Hstep & Hapi') & Hrd' & Hbytes & Harr).
  cbn [fst snd] in *.
  destruct Hrf as [Ha0 Hgzf']. rewrite gzw_wz in Ha0 by lia. subst a0'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x58)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x58)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after gzread *)
  assert (Hf'nn : f' <> None) by (intros E; apply Hnn; exact (proj1 Hstep E)).
  destruct f' as [g'|]; [| exfalso; apply Hf'nn; reflexivity].
  assert (Hmd' : forall g0, Some g' = Some g0 -> g_mode g0 = GZ_READ).
  { intros g0 E. injection E as <-. destruct f as [g|]; [| exfalso; apply Hnn; reflexivity].
    destruct Hstep as [_ Hs]. destruct (Hs g g' eq_refl eq_refl) as (Em & _). rewrite Em. exact (Hmd g eq_refl). }
  apply genvW_split in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hag_file : agree_on m m' (mf_addr out) FILE_BLOCK).
  { apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (mf_blk out) c _ (mf_ptr out) FILE_BLOCK a); [left; reflexivity| exact Ha].
    - cbn [outside]. unfold FILE_BLOCK in Ha. split; [lia| exact I]. }
  pose proof (wfile_st_agree _ _ _ _ _ _ Hwf Hag_file) as Hwf'.
  assert (Hlk' : lock_okH m' (wz RATP) (mf_addr out) lk).
  { apply (lock_okH_after _ _ _ m m' _ _ _ _ Hfr1); [| exact Hlk]. intros a Ha. cbn [outside]. unfold RATP in *.
    split; [lia| exact I]. }
  assert (Hst' : ofl_cells m' (mf_addr out) /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr1); try assumption; intros a Ha; cbn [outside];
      unfold OFL_LOCK in *; (split; [lia| exact I]). }
  destruct Hst' as [Hofl' Herr'].
  assert (Hj' : exists j, rw_cells usegs m' sp2 [CB 20 j]).
  { destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
  assert (Hev' : exists v, rw_cells usegs m' (sp2 + 20) [C4 v]).
  { destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
  assert (Hsv' : rw_cells usegs m' (sp2 + 49176) [C8 r3; C8 r2; C8 r1; C8 r0; C8 rr]).
  { apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
  unfold rd_arrG in Harr.
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' f ++ mf_blk out) (wz sp2) tp lo s s' m m' (wz sp0) (wz sp2) [(sp2 + 24, sp2 + 24 + 49152)] GZU_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  clear Hfr0 Hag_file.
  (* the result's sign *)
  unfold implM. apply impl_from_evt.
  zstep.
  assert (Hlts : bv_lts (wz len) (wz 0) = (len <? 0))
    by (unfold bv_lts; rewrite (mg_signed64 len) by lia; reflexivity).
  rewrite Hlts.
  destruct (Z.ltb_spec len 0) as [Hneg|Hnn0]; cbv_concl_iota.
  - (* len < 0: gzerror(in, &err), the assert, error(msg); the model's err decides first *)
    unfold GzLib.gzerror.
    destruct (not_rw g') eqn:Hrw.
    { cbv_concl_iota. apply evt_done. ileave. unfold massert. cbv_concl_iota. apply implM_munr_bind. }
    cbv_concl_iota.
    destruct ((g_err g' =? Z_ERRNO) || (g_err g' =? Z_MEM_ERROR)) eqn:Hb.
    2: { apply evt_done. ileave. unfold massert. cbv_concl_iota. apply implM_munr_bind. }
    zstep. zstep. zstep. ileave.
    unfold massert. cbv_concl_iota. apply implM_retb.
    apply (implM_insert (GzLib.gzerror (Some g'))).
    eapply implM_bind.
    { apply implM_reach.
      pose proof (grM_gzerror2 vsnprintf (Some g') file (sp2 + 20) Hapi') as HR.
      unfold gz_contract, call_contract in HR.
      eapply HR.
      - apply genvW_split. exact Henv'.
      - split; [split; [exact Hgzf'| reflexivity]|]. split; [reflexivity|].
        intros _. split.
        + (*         (TL 05:20Z item 2): U6's gzerror client is aclient gclientW: also E mod 4 = 0 *)
          unfold UGzLeaf.aclient. split; [split; [left; rewrite unsigned_lit by lia; unfold cl_add; cbn [cl_B]; lia|]|].
          * unfold loc_away, LOCALE_CELL, RATP. lia.
          * rewrite Esp2. clear - Hsp. Z.div_mod_to_equations. lia.
        + exact Hev'.
      - rewrite unsigned_lit by lia. vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzerror). lia.
      - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros r s'' ms'' [Hpost Hleaf2].
    unfold mret in Hleaf2. cbn [tleaf] in Hleaf2. injection Hleaf2 as Er Es. subst r s''.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F'' & fc''
                       & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & HR').
    subst ms''.
    (* the message in error()'s shape, before the handle's blocks go back to the client *)
    assert (Hmsgp' : msg_atS m'' (sp0 - 49216) stk_fprintf (fst (GzLib.gzerror (Some g'))) b0).
    { destruct HR' as (_ & _ & Hm0).
      apply (gzerr_msg_atS _ s' m'' (wz sp2) tp lo (sp0 - 49216) stk_fprintf g' b0 Henv'' (HMSr g' Hapi' (Hmd' g' eq_refl)));
        [lia| exact Hm0]. }
    unfold GzLib.gzerror in Hmsgp'. rewrite Hrw in Hmsgp'. cbv iota in Hmsgp'. cbn [fst] in Hmsgp'.
    unfold GzLib.gzerror in HR'. rewrite Hrw in HR'. cbv iota in HR'. cbn [fst snd] in HR'.
    destruct HR' as (Hgzf'' & Herrc & Hmsgp).
    assert (E0 : (sp2 + 20 =? 0) = false) by (apply Z.eqb_neq; lia). rewrite E0 in Hfr'. cbv iota in Hfr'.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x90)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x90)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    specialize (Herrc ltac:(lia)). rewrite gzw_wz in Herrc.
    (* the world after gzerror *)
    apply genvW_split in Henv''.
    pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
    assert (Hwf'' : wfile_st m'' (mf_addr out) (mf_fd out) lk (mf_buf out)).
    { apply (wfile_st_agree m' m'' _ _ _ _ Hwf'). apply (agree_gframeW _ _ _ m' m'' _ _ _ _ Hfr'); [lia | unfold FILE_BLOCK; lia|].
      intros a Ha. split.
      - apply (gkept_add (mf_blk out) c _ (mf_ptr out) FILE_BLOCK a); [left; reflexivity| exact Ha].
      - cbn [outside]. unfold FILE_BLOCK in Ha. split; [lia| exact I]. }
    assert (Hlk'' : lock_okH m'' (wz RATP) (mf_addr out) lk).
    { apply (lock_okH_after _ _ _ m' m'' _ _ _ _ Hfr1'); [| exact Hlk']. intros a Ha. cbn [outside]. unfold RATP in *.
      split; [lia| exact I]. }
    assert (Hst'' : ofl_cells m'' (mf_addr out) /\ stderr_wfileE m'').
    { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr1'); try assumption; intros a Ha; cbn [outside];
        unfold OFL_LOCK in *; (split; [lia| exact I]). }
    destruct Hst'' as [Hofl'' Herr''].
    assert (Hfr0' : gframeW c s' s' m' m'' (wz sp0) GZU_X0).
    { apply (gframeW_upE c s m (owned' f ++ mf_blk out) (wz sp2) tp lo s' s' m' m'' (wz sp0) (wz sp2)
               [(sp2 + 20, sp2 + 20 + 4)] GZU_X0); [exact Henv | exact Hfr1' | rewrite !unsigned_lit by lia; lia |].
      intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
    pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
    assert (Hcells'' : gzu_cells m'' sp2 r3 r2 r1 r0 rr).
    { split; [| split; [| split]].
      - destruct Hj' as [j Hj']. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hj');
          [rewrite unsigned_lit by lia; lia|].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I].
      - exists (wz (g_err g')). exact Herrc.
      - destruct Harr as [bs0 [Hbl0 Hbs0]]. exists bs0. split; [exact Hbl0|].
        apply (u8arr_after _ _ _ m' m'' _ _ _ _ Hfr1' Hbs0); [rewrite unsigned_lit by lia; lia| lia|].
        intros a Ha. cbn [outside]. split; [lia| exact I].
      - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hsv'); [rewrite unsigned_lit by lia; lia|].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
    assert (Hinv'' : gzu_inv c si s' mi m'' (Some g') file out sp0 lo tp).
    { unfold gzu_inv. rewrite <- Esp2. split; [exact Henv''|]. split; [exact Hgzf''|]. split; [exact Hapi'|]. split; [exact Hrd'|]. split; [exact Hmd'|].
      split; [discriminate|]. split; [exact Hwf''|]. split; [exact Hlk''|]. split; [exact Hofl''| split; [exact Herr''| exact Hfrm'']]. }
    (* lw err; the two codes that pass the assert reach error(msg) at 0x169e0 *)
    apply orb_true_iff in Hb. unfold Z_ERRNO, Z_MEM_ERROR in Hb.
    unfold implM. apply impl_from_evt.
    destruct Hb as [He|He]; apply Z.eqb_eq in He; rewrite He in Herrc.
    + zstep. zstep. zstep. zstep. first [if_lit | idtac]. zstep. zstep. first [if_lit | idtac]. ileave.
      subst sp2.
      eapply (gzu_err _ (Some g') c si s' mi m'' file out0 out sp0 lo).
      all: first [ eassumption | (repeat split; assumption) | exact Hmsgp' ].
    + zstep. zstep. zstep. zstep. first [if_lit | idtac]. ileave.
      subst sp2.
      eapply (gzu_err _ (Some g') c si s' mi m'' file out0 out sp0 lo).
      all: first [ eassumption | (repeat split; assumption) | exact Hmsgp' ].
  - (* len >= 0: mv s3,a0; beqz *)
    zstep. zstep.
    change ((Some g', len).2) with len.
    assert (Heqb : bv_eqb (wz len) (wz 0) = (len =? 0))
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; reflexivity).
    rewrite Heqb.
    destruct (Z.eqb_spec len 0) as [Hz|Hnz]; cbv_concl_iota.
    + (* len = 0: the loop ends at 0x16a00 *)
      apply evt_done. ileave. apply implM_ret. apply evt_done.
      subst sp2. unfold gzu_exit.
      do 21 eexists. split; [reflexivity|]. split; [exact Hfc'|]. split; [exact Eout|]. split.
      * split; [exact Henv'|]. split; [exact Hgzf'|]. split; [exact Hapi'|]. split; [exact Hrd'|]. split; [exact Hmd'|].
        split; [discriminate|]. split; [exact Hwf'|]. split; [exact Hlk'|]. split; [exact Hofl'| split; [exact Herr'| exact Hfrm']].
      * split; [exact Hj'| split; [exact Hev'| split; [exact Harr| exact Hsv']]].
    + (* len > 0: fwrite(buf, 1, len, out) *)
      destruct Hleaf as [Hl|Hl]; [lia|].
      destruct (zlen bs <=? MG_BUFLENW) eqn:Hbl.
      2: { apply evt_done. ileave. unfold massert. cbv_concl_iota. apply implM_munr_bind. }
      apply Z.leb_le in Hbl. unfold MG_BUFLENW in Hbl.
      zstep. zstep. zstep. zstep. zstep. ileave.
      unfold massert. cbv_concl_iota. apply implM_retb.
      assert (Henvw : genvW (cl_add (owned' (Some g')) c) s' m' (mf_blk out) (wz sp2) tp lo).
      { apply genvW_split. apply (Lperm c s' m' (owned' (Some g') ++ mf_blk out)); [apply Permutation_app_comm| exact Henv']. }
      pose proof (wfile_st_buf _ _ _ _ _ Hwf') as Hbuf1.
      eapply implM_bind.
      { pose proof (HFW out (sp2 + 24) bs s' lk ltac:(rewrite Eout; exact Hwr) ltac:(rewrite Hmfd; exact Hfd)
                      ltac:(lia)) as HR.
        unfold call_contract in HR.
        eapply HR.
        - exact Henvw.
        - split; [reflexivity|]. split; [exact Hwf'|]. split; [exact Hlk'|]. split; [exact Hbytes|]. split.
          + split; [left; rewrite unsigned_lit by lia; unfold cl_add; cbn [cl_B]; lia|].
            unfold loc_away, LOCALE_CELL, RATP. lia.
          + split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
            split; [rewrite Hl; reflexivity| rewrite Hmf; reflexivity].
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros [w out'] s'' ms'' Hpost.
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F'' & fc''
                         & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & HR').
      subst ms''. cbn [fst snd] in HR'. destruct HR' as (Ha0' & Hw & Eout' & Hwf'' & Hrk). subst b0.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x78)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x78)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      (* the world after fwrite *)
      apply genvW_split in Henv''.
      apply (Lperm _ _ _ _ (owned' (Some g') ++ mf_blk out)) in Henv''; [| apply Permutation_app_comm].
      pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
      assert (Hgzf'' : gzf' s'' m'' file (Some g')).
      { assert (Hk : keeps usegs (fp_of gaddr (owned' (Some g'))) m' m'')
          by (apply (keeps_add_gframeW (owned' (Some g')) c s' s'' m' m'' (wz sp2) [] Hfr'); intros; exact I).
        exact (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
                 grW_zrd_keep_law grW_zri_keep_law s' s'' m' m'' file g' Hgzf' (proj1 (Hapi' g' eq_refl)) Hk). }
      assert (Hlk'' : lock_okH m'' (wz RATP) (mf_addr out) lk)
        by (apply (lock_okH_after _ _ _ m' m'' _ _ _ _ Hfr1'); [intros; exact I| exact Hlk']).
      assert (Hst'' : ofl_cells m'' (mf_addr out) /\ stderr_wfileE m'').
      { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr1'); try assumption; intros; exact I. }
      destruct Hst'' as [Hofl'' Herr''].
      assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) GZU_X0).
      { apply (gframeW_upE c s m (owned' f ++ mf_blk out) (wz sp2) tp lo s' s'' m' m'' (wz sp0) (wz sp2) [] GZU_X0);
          [exact Henv | exact Hfr1' | rewrite !unsigned_lit by lia; lia |].
        intros; exact I. }
      pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
      assert (Hrd'' : rd_okG rd_file (Some g') s'') by (intros g0 E Hm; apply Hrk; apply Hrd'; assumption).
      assert (Hcells'' : gzu_cells m'' sp2 r3 r2 r1 r0 rr).
      { split; [| split; [| split]].
        - destruct Hj' as [j Hj']. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hj');
            [rewrite unsigned_lit by lia; lia| intros; exact I].
        - destruct Hev' as [v Hev']. exists v. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hev');
            [rewrite unsigned_lit by lia; lia| intros; exact I].
        - destruct Harr as [bs0 [Hbl0 Hbs0]]. exists bs0. split; [exact Hbl0|].
          apply (u8arr_after _ _ _ m' m'' _ _ _ _ Hfr1' Hbs0); [rewrite unsigned_lit by lia; lia| lia| intros; exact I].
        - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hsv'); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
      assert (Emf' : mf_blk out' = mf_blk out) by (rewrite Eout'; reflexivity).
      assert (Ema' : mf_addr out' = mf_addr out) by (rewrite Eout'; reflexivity).
      assert (Emd' : mf_fd out' = mf_fd out) by (rewrite Eout'; reflexivity).
      (* sext.w a0; beq s3,a0: the whole buffer was written, the loop goes on *)
      unfold implM. apply impl_from_evt.
      zstep. zstep.
      assert (Ew : bv_swrap 32 (w + 0) = len).
      { rewrite Z.add_0_r, Hw, <- Hl. unfold bv_swrap, bv_wrap.
        change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
        rewrite Z.mod_small by lia. lia. }
      rewrite Ew.
      replace (bv_eqb (wz len) (wz len)) with true by (symmetry; unfold bv_eqb; apply Z.eqb_eq; reflexivity).
      replace (w =? len) with true by (symmetry; apply Z.eqb_eq; lia).
      cbv_concl_iota. apply evt_done. ileave.
      (* the next round *)
      subst sp2.
      assert (Eo : out' = mf_with_buf (mf_buf out') out0).
      { transitivity (mf_with_buf (mf_buf out') out); [exact Eout'|]. rewrite Eout at 1. reflexivity. }
      assert (Hroom' : gzu_room lo (sp0 - 49216)) by (repeat split; assumption).
      assert (Hpm' : 49152 * Z.of_nat fuel <= POS_MAX) by lia.
      assert (Hgr' : gz_room (Some g') (49152 * Z.of_nat fuel)).
      { intros g0 E. injection E as <-. destruct f as [g|]; [| exfalso; apply Hnn; reflexivity].
        destruct Hstep as [_ Hs]. destruct (Hs g g' eq_refl eq_refl) as (_ & _ & Hu & _).
        specialize (Hgr g eq_refl). unfold gz_used in Hu. lia. }
      assert (Hinv' : gzu_inv c si s'' mi m'' (Some g') file out' sp0 lo tp).
      { unfold gzu_inv. rewrite Emf', Ema', Emd'.
        split; [exact Henv''|]. split; [exact Hgzf''|]. split; [exact Hapi'|]. split; [exact Hrd''|]. split; [exact Hmd'|].
        split; [discriminate|]. split; [exact Hwf''|]. split; [exact Hlk''|]. split; [exact Hofl''| split; [exact Herr''| exact Hfrm'']]. }
      apply (IH c si s'' mi m'' (Some g') file out0 out' sp0 lo); assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The tail: fclose, gzclose, their error lines, the epilogue                *)
(* ------------------------------------------------------------------------- *)

(** After gzclose: no block owned, the open-file list empty. *)
Definition gze_inv (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (tp : word) : Prop :=
  genvW c s m [] (wz (sp0 - 49216)) tp lo /\ ofl_cells m 0 /\ stderr_wfileE m /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** gz_uncompress's return. *)
Definition gzu_post (c : gcl) (si : GSt) (mi : mem) (sp0 lo : Z)
    (ra gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : unit -> GSt -> machine_state -> Prop :=
  gz_post usegs genvW gframeW ra (wz sp0) gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 c si mi lo GZU_X0 []
    (fun _ => []) (fun _ s' m' _ => ofl_cells m' 0 /\ stderr_wfileE m').

(** The frame's cells are free stack. *)
Lemma gzu_cells_stk : forall m sp2 r3 r2 r1 r0 rr, gzu_cells m sp2 r3 r2 r1 r0 rr -> stk usegs m sp2 (sp2 + 49216).
Proof.
  intros m sp2 r3 r2 r1 r0 rr ((j & Hj) & (v & Hv) & (bs & Hbl & Hbs) & Hsv).
  pose proof (stk_of_rw_cells usegs _ _ _ Hj) as S1. pose proof (stk_of_rw_cells usegs _ _ _ Hv) as S2.
  pose proof (stk_of_rw_cells usegs _ _ _ (rw_cells_of_u8arr _ _ _ Hbs)) as S3.
  pose proof (stk_of_rw_cells usegs _ _ _ Hsv) as S4.
  cbn [cells_size csize Nat.add] in S1, S2, S3, S4. rewrite Nat.add_0_r in S3. rewrite Hbl in S3.
  lazymatch type of S1 with stk _ _ _ ?h => replace h with (sp2 + 20) in S1 by lia end.
  lazymatch type of S2 with stk _ _ _ ?h => replace h with (sp2 + 24) in S2 by lia end.
  lazymatch type of S4 with stk _ _ _ ?h => replace h with (sp2 + 49216) in S4 by lia end.
  pose proof (stk_merge usegs m _ _ _ S1 S2 ltac:(destruct S1 as (A & B & _); destruct S2 as (C & D & _); lia)) as S12.
  pose proof (stk_merge usegs m _ _ _ S12 S3 ltac:(destruct S12 as (A & B & _); destruct S3 as (C & D & _); lia)) as S123.
  replace (sp2 + 24 + 49152) with (sp2 + 49176) in S123 by lia.
  exact (stk_merge usegs m _ _ _ S123 S4 ltac:(destruct S123 as (A & B & _); destruct S4 as (C & D & _); lia)).
Qed.

(** The epilogue at 0x16a18: sp back by 47184, the five loads, sp back by 2032, ret. *)
Lemma gzu_epi : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gze_inv c si s mi m sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  evt usegs (gzu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11 tt s)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xe0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 r3 r2 r1 r0 rr F fc Hroom HB Henv0 Hinv Hcells Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hofl & Herr & Hfrm).
  pose proof (gzu_cells_stk _ _ _ _ _ _ _ Hcells) as Hstk.
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  do 10 zstep.
  replace (sp0 - 49216 + 49216) with sp0 by lia.
  replace (sp0 - 49216 + 49216) with sp0 in Hstk by lia.
  apply evt_done. unfold gzu_post, gz_post.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m [] (wz sp0) (wz (sp0 - 49216)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; assumption.
Qed.


(** error("failed gzclose") at 0x16a68, then (j 0x16a18) the epilogue. *)
Lemma gze_err : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gze_inv c si s mi m sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  implM usegs (mg_error (Some (str "failed gzclose"))) s
    (gzu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x130)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Hinv Hcells Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as Hroom0. pose proof Hcells as Hcells0.
  destruct Hinv as (Henv & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  apply implM_post_evt.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 9 zstep. apply evt_done.
  eapply implM_mono.
  { pose proof (HER (Some (str "failed gzclose")) s) as HR. unfold call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. apply msg_gzclose_atS; [exact Hmi| rewrite unsigned_lit by lia; lia].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr' & Hrk).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x154)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x154)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst : forall a, sp0 - 49216 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 49216)) tp lo s s' m m' (wz sp0) (wz (sp0 - 49216)) MG_STDERR_IV GZU_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzu_cells m' (sp0 - 49216) r3 r2 r1 r0 rr).
  { split; [| split; [| split]].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hbuf as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      apply (u8arr_after _ _ _ m m' _ _ _ _ Hfr Hbs); [rewrite unsigned_lit by lia; lia| lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  zstep.
  apply (gzu_epi c si s' mi m' sp0 lo O0); try assumption.
  split; [exact Henv'|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm'].
Qed.

(** After fclose, before gzclose: the handle's blocks owned, the open-file list empty. *)
Definition gzc_inv (c : gcl) (si s : GSt) (mi m : mem) (fin : option G) (file : Z) (sp0 lo : Z) (tp : word) : Prop :=
  genvW c s m (owned' fin) (wz (sp0 - 49216)) tp lo
  /\ gzf' s m file fin /\ api_okG fin /\ rd_okG rd_file fin s /\ (forall g, fin = Some g -> g_mode g = GZ_READ)
  /\ fin <> None /\ ofl_cells m 0 /\ stderr_wfileE m /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** gzclose(in) at 0x16a0c, its error line, the epilogue. *)
Lemma gzu_close : forall (fin : option G) (c : gcl) (si s : GSt) (mi m : mem) (file sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzc_inv c si s mi m fin file sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  implM usegs (mg_gzu_end gops gfuel fin) s
    (gzu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xd4)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fin c si s mi m file sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Hinv Hcells Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as Hroom0.
  destruct Hinv as (Henv & Hgzf & Hapi & Hrd & Hmd & Hnn & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  unfold mg_gzu_end. eapply implM_bind.
  { pose proof (grM_gzclose_rd vsnprintf gfuel fin file Hapi Hmd) as HR.
    unfold gz_contract, call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [split; [exact Hgzf| reflexivity]| exact Hrd].
    - rewrite unsigned_lit by lia. vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzclose). lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [fin' rc] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Ha0 & Hrc & Hafter & Hnone)).
  subst ms'. cbn [fst snd] in *. rewrite gzw_wz in Ha0. subst b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xdc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xdc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  destruct fin as [g|]; [| exfalso; apply Hnn; reflexivity].
  rewrite (Hnone g eq_refl (Hmd g eq_refl)) in Henv'. cbn [owned] in Henv'.
  (* the world after gzclose *)
  assert (Hst : forall a, sp0 - 49216 <= a -> outside [] a) by (intros; exact I).
  assert (Hsta : ofl_cells m' 0 /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g)) (wz (sp0 - 49216)) tp lo s s' m m' (wz sp0) (wz (sp0 - 49216)) [] GZU_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzu_cells m' (sp0 - 49216) r3 r2 r1 r0 rr).
  { split; [| split; [| split]].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hev);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hbuf as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      apply (u8arr_after _ _ _ m m' _ _ _ _ Hfr Hbs); [rewrite unsigned_lit by lia; lia| lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hinv' : gze_inv c si s' mi m' sp0 lo tp).
  { split; [exact Henv'|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm']. }
  (* bnez a0 *)
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 rc Hrc). unfold Z_OK.
  destruct (Z.eqb_spec rc 0) as [Hz|Hnz]; cbv [negb]; cbv_concl_iota.
  - apply evt_done. ileave. apply implM_ret.
    apply (gzu_epi c si s' mi m' sp0 lo O0); assumption.
  - apply evt_done. ileave.
    apply (gze_err c si s' mi m' sp0 lo O0); assumption.
Qed.

(** error("failed fclose") at 0x16a40, then (j 0x16a0c) gzclose. *)
Lemma gzc_err : forall (fin : option G) (c : gcl) (si s : GSt) (mi m : mem) (file sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzc_inv c si s mi m fin file sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  implM usegs (mbind (mg_error (Some (str "failed fclose"))) (fun _ => mg_gzu_end gops gfuel fin)) s
    (gzu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x108)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fin c si s mi m file sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Hinv Hcells Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as Hroom0.
  destruct Hinv as (Henv & Hgzf & Hapi & Hrd & Hmd & Hnn & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  set (O2 := owned' fin) in *.
  unfold implM. apply impl_from_evt.
  do 9 zstep. ileave.
  eapply implM_bind.
  { pose proof (HER (Some (str "failed fclose")) s) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. apply msg_fclose_atS; [exact Hmi| rewrite unsigned_lit by lia; lia].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr' & Hrk).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x12c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x12c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 49216 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m O2 (wz (sp0 - 49216)) tp lo s s' m m' (wz sp0) (wz (sp0 - 49216)) MG_STDERR_IV GZU_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  destruct fin as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hgzf' : gzf' s' m' file (Some g)).
  { assert (Hk : keeps usegs (fp_of gaddr O2) m m').
    { apply (keeps_add_gframeW O2 c s s' m m' (wz (sp0 - 49216)) MG_STDERR_IV Hfr).
      intros a Ha. destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha) as [A1 A2].
      unfold MG_STDERR_IV. cbn [outside]. split; [lia| exact I]. }
    exact (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s' m m' file g Hgzf (proj1 (Hapi g eq_refl)) Hk). }
  assert (Hrd' : rd_okG rd_file (Some g) s') by (intros g0 E Hm; apply Hrk; apply Hrd; assumption).
  assert (Hcells' : gzu_cells m' (sp0 - 49216) r3 r2 r1 r0 rr).
  { split; [| split; [| split]].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hbuf as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      apply (u8arr_after _ _ _ m m' _ _ _ _ Hfr1 Hbs); [rewrite unsigned_lit by lia; lia| lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  unfold implM. apply impl_from_evt.
  zstep. ileave.
  apply (gzu_close (Some g) c si s' mi m' file sp0 lo O0); try assumption.
  unfold O2 in Henv'.
  split; [exact Henv'|]. split; [exact Hgzf'|]. split; [exact Hapi|]. split; [exact Hrd'|]. split; [exact Hmd|].
  split; [discriminate|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm'].
Qed.


(** fclose(out) at 0x16a00, its error line, then gzclose. *)
Lemma gzu_tail : forall (fin : option G) (out0 out : mfile) (c : gcl) (si s : GSt) (mi m : mem) (file sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  out = mf_with_buf (mf_buf out) out0 -> mf_wr out0 = true -> 3 <= mf_fd out0 < 2 ^ 31 ->
  rblock_range (mf_addr out0) FILE_BLOCK ->
  sp0 mod 16 = 0 -> gzu_room lo (sp0 - 49216) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzu_inv c si s mi m fin file out sp0 lo tp -> gzu_cells m (sp0 - 49216) r3 r2 r1 r0 rr -> frm0 fc ->
  implM usegs (mg_gzu_tail gops gfuel fin out) s
    (gzu_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 49216)) gp tp t0 t1 t2 (wz file) (wz (mf_addr out0)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xc8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fin out0 out c si s mi m file sp0 lo O0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 r3 r2 r1 r0 rr F fc Eout Hwr Hfd Hrb Hsp Hroom HB Henv0 Hinv Hcells Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as Hroom0.
  destruct Hinv as (Henv & Hgzf & Hapi & Hrd & Hmd & Hnn & Hwf & Hlk & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hbuf & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hmf : mf_addr out = mf_addr out0) by (rewrite Eout; reflexivity).
  assert (Hmfd : mf_fd out = mf_fd out0) by (rewrite Eout; reflexivity).
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  unfold mg_gzu_tail. eapply implM_bind.
  { pose proof (HFC out s lk ltac:(rewrite Eout; exact Hwr) ltac:(rewrite Hmfd; exact Hfd)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. apply (Lperm c s m (owned' fin ++ mf_blk out)); [apply Permutation_app_comm| exact Henv].
    - split; [reflexivity|]. split; [exact Hwf|]. split; [exact Hlk|]. split; [rewrite Hmf; exact Hrb|]. split; [exact Hofl|].
      rewrite Hmf; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 49216) with (sp0 + (-3076) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Ha0 & Hr01 & Hofl' & Hrk)).
  subst ms' b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xd0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xd0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 49216 <= a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a)
    by (intros a Ha; cbn [outside]; unfold OFL_HEAD; split; [lia| exact I]).
  assert (Herr' : stderr_wfileE m').
  { apply (stderr_wfileE_agree m m' Herr). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' fin ++ mf_blk out) (wz (sp0 - 49216)) tp lo s s' m m' (wz sp0) (wz (sp0 - 49216))
             [(OFL_HEAD, OFL_HEAD + 8)] GZU_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  destruct fin as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hgzf' : gzf' s' m' file (Some g)).
  { assert (Hk : keeps usegs (fp_of gaddr (owned' (Some g))) m m').
    { apply (keeps_add_gframeW (owned' (Some g)) c s s' m m' (wz (sp0 - 49216)) [(OFL_HEAD, OFL_HEAD + 8)] Hfr).
      intros a Ha. assert (Ha' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk out)) a).
      { intros Ho. apply Ha. rewrite fp_of_app in Ho. exact (outside_app_l _ _ _ Ho). }
      destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha') as [A1 A2].
      cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
    exact (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s' m m' file g Hgzf (proj1 (Hapi g eq_refl)) Hk). }
  assert (Hrd' : rd_okG rd_file (Some g) s') by (intros g0 E Hm; apply Hrk; apply Hrd; assumption).
  assert (Hcells' : gzu_cells m' (sp0 - 49216) r3 r2 r1 r0 rr).
  { split; [| split; [| split]].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hbuf as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      apply (u8arr_after _ _ _ m m' _ _ _ _ Hfr1 Hbs); [rewrite unsigned_lit by lia; lia| lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hinv' : gzc_inv c si s' mi m' (Some g) file sp0 lo tp).
  { split; [exact Henv'|]. split; [exact Hgzf'|]. split; [exact Hapi|]. split; [exact Hrd'|]. split; [exact Hmd|].
    split; [discriminate|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm']. }
  (* bnez a0 *)
  unfold implM. apply impl_from_evt.
  zstep.
  destruct Hr01 as [-> | ->].
  - first [if_lit | idtac]. change (0 =? 0) with true. cbv_concl_iota.
    apply evt_done. ileave. apply implM_retb.
    apply (gzu_close (Some g) c si s' mi m' file sp0 lo O0); assumption.
  - first [if_lit | idtac]. change (-1 =? 0) with false. cbv_concl_iota.
    apply evt_done. ileave.
    apply (gzc_err (Some g) c si s' mi m' file sp0 lo O0); assumption.
Qed.


(** gz_uncompress(in, out) at 0x16938: the prologue and its probes, the loop, the tail. *)
Theorem gzu_ok : forall (fuel : nat) (f : option G) (file : Z) (out : mfile)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gcl) (s : GSt) (lo : Z),
  genvW c s m (owned' f ++ mf_blk out) sp tp lo ->
  gzu_room lo (bv_unsigned sp - 49216) -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  mf_wr out = true -> 3 <= mf_fd out < 2 ^ 31 -> rblock_range (mf_addr out) FILE_BLOCK ->
  49152 * Z.of_nat fuel <= POS_MAX -> gz_room f (49152 * Z.of_nat fuel) ->
  gzf' s m file f -> api_okG f -> rd_okG rd_file f s -> (forall g, f = Some g -> g_mode g = GZ_READ) -> f <> None ->
  wfile_st m (mf_addr out) (mf_fd out) lk (mf_buf out) -> lock_okH m (wz RATP) (mf_addr out) lk ->
  ofl_cells m (mf_addr out) -> stderr_wfileE m ->
  a0 = wz file -> a1 = wz (mf_addr out) ->
  implM usegs (mg_gz_uncompress gops gfuel fuel f out) s
    (gzu_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_gz_uncompress)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros Henv Hroom Hsp Hfc Hwr Hfd Hrb Hpm Hgr Hgzf Hapi Hrd Hmd Hnn Hwf Hlk Hofl Herr Ha0 Ha1.
  subst a0 a1.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Hroom as Hroom0. destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5).
  pose proof Hst as (Hlo0 & _ & _).
  unfold implM. apply impl_from_evt.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 40%nat Hst.
  do 9 zstep.
  eapply (mg_probe_loop0 11 _ _ lo (bv_unsigned sp + -40) (bv_unsigned sp + -2032 - 45056) (bv_unsigned sp + -2032));
    try lia; try assumption.
  intros m1 ST1 MI1 MU1 WM1.
  do 6 zstep.
  set (sp0 := bv_unsigned sp) in *.
  replace (sp0 + -2032 - 45056 + -2128) with (sp0 - 49216) by lia.
  change (wz 67528) with (wz MSG_FWRITE).
  (* the saves survive the probes *)
  assert (FR1 : rw_cells usegs m1 (sp0 + -40) [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_transport usegs [(lo, sp0 + -40)] m0 m1 _ _ FR MU1 WM1).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  (* buf, err, junk carved from the free stack the probes leave *)
  destruct (stk_carve usegs m1 lo (sp0 + -40) (Z.to_nat 49152) ST1 ltac:(lia)) as (STb & jb & FRb).
  replace (sp0 + -40 - Z.of_nat (Z.to_nat 49152)) with (sp0 - 49216 + 24) in STb, FRb by lia.
  destruct (stk_carve usegs m1 lo (sp0 - 49216 + 24) (Z.to_nat 4) STb ltac:(lia)) as (STe & je & FRe).
  replace (sp0 - 49216 + 24 - Z.of_nat (Z.to_nat 4)) with (sp0 - 49216 + 20) in STe, FRe by lia.
  destruct (stk_carve usegs m1 lo (sp0 - 49216 + 20) (Z.to_nat 20) STe ltac:(lia)) as (STj & jj & FRj).
  replace (sp0 - 49216 + 20 - Z.of_nat (Z.to_nat 20)) with (sp0 - 49216) in STj, FRj by lia.
  assert (Hcells : gzu_cells m1 (sp0 - 49216) s3 s2 s1 s0 ra).
  { split; [| split; [| split]].
    - exists jj. exact FRj.
    - pose proof (cb_len _ _ _ _ FRe) as Le. exists (le_bytes_to_word je). apply rw_cells_cb4_c4.
      replace (Z.to_nat 4) with 4%nat in FRe by reflexivity. exact FRe.
    - exists jb. split; [rewrite (cb_len _ _ _ _ FRb); lia| exact (u8arr_of_rw_cells usegs _ _ _ _ FRb)].
    - replace (sp0 - 49216 + 49176) with (sp0 + -40) by lia. exact FR1. }
  (* env at sp2, and what the probes and saves keep of the caller *)
  assert (MU01 : munch [(lo, sp0)] m m1).
  { apply (munch_trans _ m m0 m1 MU). apply (munch_weaken [(lo, sp0 + -40)]); [| exact MU1].
    intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  pose proof (wmono_trans usegs _ _ _ WM WM1) as WM01.
  assert (MUt : munch ((lo, sp0) :: fp_of gaddr (owned' f ++ mf_blk out)) m m1).
  { apply (munch_weaken [(lo, sp0)]); [| exact MU01]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c s m m1 (owned' f ++ mf_blk out) sp (wz (sp0 - 49216)) tp lo Henv
                ltac:(rewrite unsigned_lit by lia; unfold sp0; lia) MUt WM01 MI1) as Henv1.
  assert (Hlow : forall a, a < lo -> outside [(lo, sp0)] a) by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  destruct f as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hgzf1 : gzf' s m1 file (Some g)).
  { apply (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s m m1 file g Hgzf (proj1 (Hapi g eq_refl))).
    apply (munch_keeps usegs [(lo, sp0)] _ m m1 MU01 WM01).
    intros x Hx. apply Hlow.
    assert (Hx' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk out)) x)
      by (intros Ho; apply Hx; rewrite fp_of_app in Ho; exact (outside_app_l _ _ _ Ho)).
    destruct (genvW_fp _ _ _ _ _ _ _ x Henv Hx') as [A1 A2]. lia. }
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr out) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr out)) with (mf_addr out) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  assert (Hwf1 : wfile_st m1 (mf_addr out) (mf_fd out) lk (mf_buf out)).
  { apply (wfile_st_agree m m1 _ _ _ _ Hwf). apply (agree_of_munch _ _ _ _ _ MU01). intros a Ha. apply Hlow.
    unfold FILE_BLOCK in Ha. lia. }
  assert (Hlk1 : lock_okH m1 (wz RATP) (mf_addr out) lk).
  { apply (lock_okH_munch _ m m1 _ _ MU01); [| exact Hlk]. intros a Ha. apply Hlow. unfold RATP in *. lia. }
  assert (Hofl1 : ofl_cells m1 (mf_addr out)).
  { apply (ofl_cells_agree m m1 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU01). intros a Ha. apply Hlow.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m m1 Herr). apply (agree_of_munch _ _ _ _ _ MU01). intros a Ha. apply Hlow. lia. }
  assert (Hfrm1 : gframeW c s s m m1 (wz sp0) GZU_X0).
  { unfold sp0. rewrite Z_to_bv_bv_unsigned.
    apply (Lloc c s m m1 sp GZU_X0 lo); [exact MU01 | exact WM01 | exists (owned' (Some g) ++ mf_blk out), tp, lo;
      split; [exact Henv| lia]]. }
  assert (Hinv1 : gzu_inv c s s m m1 (Some g) file out sp0 lo tp).
  { split; [exact Henv1|]. split; [exact Hgzf1|]. split; [exact Hapi|]. split; [exact Hrd|]. split; [exact Hmd|].
    split; [discriminate|]. split; [exact Hwf1|]. split; [exact Hlk1|]. split; [exact Hofl1| split; [exact Herr1| exact Hfrm1]]. }
  assert (Eo : out = mf_with_buf (mf_buf out) out) by (destruct out; reflexivity).
  (* the loop, then the tail *)
  apply evt_done. ileave.
  unfold mg_gz_uncompress. eapply implM_bind.
  { eapply (gzu_loop fuel c s s m m1 (Some g) file out out sp0 lo); eassumption. }
  intros [fin' out'] s' ms' Hex.
  destruct Hex as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v2 & v3 & u3 & u4 & u5 & u6 & F' & fc'
                   & m' & Ems & Hfc' & Eout' & Hinv' & Hcells'). subst ms'. cbn [fst snd] in *.
  apply (gzu_tail fin' out out' c s s' m m' file sp0 lo (owned' (Some g) ++ mf_blk out)); try assumption.
  unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv.
Qed.

End Gzu.
