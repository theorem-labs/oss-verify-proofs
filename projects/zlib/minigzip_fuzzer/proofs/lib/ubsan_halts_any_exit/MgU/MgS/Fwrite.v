(** * MgS.Fwrite —         (minigzip S2, 2026-11-03): musl's fwrite (0x287d0) on a fopen'd write FILE whose lock
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    word is -1, against [GzStdioMg.mg_fwrite].

    fwrite(src, 1, n, f) skips FLOCK (lock < 0) and calls __fwritex (0x28698): a fresh FILE (wend = 0) goes through
    __towrite (0x28888: mode |= mode - 1, wbase = wpos = buf, wend = buf + 1024); then either the bytes fit
    (memcpy to wpos, wpos += n) or __fwritex tail-calls f->write = __stdio_write ([MgS.StdioWriteF]), one writev of
    the buffered bytes and [src].  The FILE in memory is [wfile_st]: fresh with nothing buffered, or active with
    [b] buffered at buf. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_sn_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex_gen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioWriteF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b8 := (Z_to_bv 8).

Definition FWRITE_STACK : Z := 64 + WVF_DEPTH.

Local Ltac lit8_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a (Z_to_le_bytes 8 ?z)) _) =>
      is_Zlit z;
      change (write_to_mem m a (Z_to_le_bytes 8 z)) with (write_to_mem m a (le8 (wz z))); mem_after_store
  | _ => idtac
  end.
Local Ltac zstep8 := zstep; lit8_fix.

(** A hypothesis the stepper should not see (it drops cells whose size is symbolic). *)
Local Definition fwh (P : Prop) : Prop := P.
Local Ltac fwh_hide H := let T := type of H in change (fwh T) in H.

Local Ltac br_lit :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false | replace c with false
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia)
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_le; lia)
          | replace c with true by (timeout 5 (vm_compute; reflexivity)) (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)) ]; (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
    cbv_concl_iota
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

Lemma fw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A (cs1 ++ cs2) <-> rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof. intros. apply MgU.P.F_fwritex.rw_cells_app. Qed.

(** A write FILE's buffer: the 8 unget bytes, [b], the rest. *)
Definition wbuf_cells (m : mem) (Fp : Z) (b : list Z) : Prop :=
  exists u j, rw_cells usegs m (Fp + 232) [CB 8 u; CB (length b) (to_bytes b); CB (1024 - length b) j].

(** A write FILE in memory: fresh (fopen's, nothing buffered) or active with [b] buffered. *)
Definition wfile_st (m : mem) (Fp fd lk : Z) (b : list Z) : Prop :=
  (b = [] /\ rw_cells usegs m Fp (ffile_cells Fp (wz 4) 0 0 0 0 0 fd (wz 0) lk (-1))
          /\ exists junk, rw_cells usegs m (Fp + 232) [CB 1032 junk])
  \/ (zlen b <= 1024
      /\ rw_cells usegs m Fp (ffile_cells Fp (wz 4) 0 0 (Fp + 1264) (Fp + 240 + zlen b) (Fp + 240) fd (wz (-1)) lk (-1))
      /\ wbuf_cells m Fp b).

(** Byte-block cells: split at [n1], merge two, an empty one. *)
Lemma cb_split2 : forall m A n1 n2 l, rw_cells usegs m A [CB (n1 + n2) l] -> length l = (n1 + n2)%nat ->
  rw_cells usegs m A [CB n1 (firstn n1 l)] /\ rw_cells usegs m (A + Z.of_nat n1) [CB n2 (skipn n1 l)].
Proof.
  intros m A n1 n2 l H HL.
  pose proof (rw_cells_split_CB usegs m A [] (n1 + n2) l [] [n1; n2] H ltac:(cbn; lia)) as H2.
  cbn [app mk_CB_cells] in H2.
  rewrite (firstn_all2 (n := n2) (skipn n1 l)) in H2 by (rewrite length_skipn; lia).
  change [CB n1 (firstn n1 l); CB n2 (skipn n1 l)] with ([CB n1 (firstn n1 l)] ++ [CB n2 (skipn n1 l)]) in H2.
  apply fw_cells_app in H2 as [P1 P2]. cbn [cells_size csize] in P2. rewrite ?Nat.add_0_r in P2.
  split; assumption.
Qed.

Lemma cb_merge2 : forall m A n1 n2 l1 l2, rw_cells usegs m A [CB n1 l1] ->
  rw_cells usegs m (A + Z.of_nat n1) [CB n2 l2] -> rw_cells usegs m A [CB (n1 + n2) (l1 ++ l2)].
Proof.
  intros m A n1 n2 l1 l2 H1 H2.
  assert (H : rw_cells usegs m A ([CB n1 l1] ++ [CB n2 l2])).
  { apply fw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite ?Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge usegs m A [] [CB n1 l1; CB n2 l2] [] H) as H3.
  cbn [app cells_size csize cells_bytes cbytes] in H3. rewrite ?Nat.add_0_r, ?app_nil_r in H3. exact H3.
Qed.

Lemma cb_empty : forall m A, 0 <= A <= 2 ^ 64 -> rw_cells usegs m A [CB 0 []].
Proof.
  intros m A HA. split; [split; [cbn; tauto | apply bytes_at_nil; lia] |].
  split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Lemma cb_len : forall m A n l, rw_cells usegs m A [CB n l] -> length l = n.
Proof. intros m A n l [[[Hwf _] _] _]. exact Hwf. Qed.

Lemma cb_bytes : forall m A n l, rw_cells usegs m A [CB n l] -> bytes_at usegs m A l.
Proof. intros m A n l [[_ H] _]. cbn [cells_bytes cbytes] in H. rewrite app_nil_r in H. exact H. Qed.

Lemma wbuf_parts : forall m Fp b, wbuf_cells m Fp b -> exists u j,
  rw_cells usegs m (Fp + 232) [CB 8 u] /\ rw_cells usegs m (Fp + 240) [CB (length b) (to_bytes b)]
  /\ rw_cells usegs m (Fp + 240 + Z.of_nat (length b)) [CB (1024 - length b) j].
Proof.
  intros m Fp b (u & j & H). exists u, j.
  change [CB 8 u; CB (length b) (to_bytes b); CB (1024 - length b) j]
    with ([CB 8 u] ++ [CB (length b) (to_bytes b)] ++ [CB (1024 - length b) j]) in H.
  apply fw_cells_app in H as [H1 H]. apply fw_cells_app in H as [H2 H3].
  cbn [cells_size csize] in H2, H3. rewrite ?Nat.add_0_r in H3.
  replace (Fp + 232 + Z.of_nat 8) with (Fp + 240) in H2, H3 by lia.
  split; [exact H1|]. split; [exact H2|]. exact H3.
Qed.

Lemma wbuf_of_parts : forall m Fp b u j,
  rw_cells usegs m (Fp + 232) [CB 8 u] -> rw_cells usegs m (Fp + 240) [CB (length b) (to_bytes b)] ->
  rw_cells usegs m (Fp + 240 + Z.of_nat (length b)) [CB (1024 - length b) j] -> wbuf_cells m Fp b.
Proof.
  intros m Fp b u j H1 H2 H3. exists u, j.
  change [CB 8 u; CB (length b) (to_bytes b); CB (1024 - length b) j]
    with ([CB 8 u] ++ [CB (length b) (to_bytes b)] ++ [CB (1024 - length b) j]).
  apply fw_cells_app. split; [exact H1|]. cbn [cells_size csize]. replace (Fp + 232 + Z.of_nat (8 + 0)) with (Fp + 240) by lia.
  apply fw_cells_app. split; [exact H2|]. cbn [cells_size csize]. rewrite ?Nat.add_0_r. exact H3.
Qed.

Lemma wbuf_fresh : forall m Fp junk, 0 <= Fp -> Fp + 1264 <= 2 ^ 64 ->
  rw_cells usegs m (Fp + 232) [CB 1032 junk] -> wbuf_cells m Fp [].
Proof.
  intros m Fp junk F0 F1 H. pose proof (cb_len _ _ _ _ H) as L.
  change 1032%nat with (8 + 1024)%nat in H, L.
  destruct (cb_split2 _ _ _ _ _ H L) as [H1 H2].
  eapply wbuf_of_parts; [exact H1 | apply cb_empty; lia |].
  cbn [length]. replace (Fp + 232 + Z.of_nat 8) with (Fp + 240 + Z.of_nat 0) in H2 by lia. exact H2.
Qed.

(** after the writev: everything was written, the buffer is empty *)
Lemma wbuf_flush : forall m Fp b u j,
  rw_cells usegs m (Fp + 232) [CB 8 u] -> rw_cells usegs m (Fp + 240) [CB (length b) (to_bytes b)] ->
  rw_cells usegs m (Fp + 240 + Z.of_nat (length b)) [CB (1024 - length b) j] -> (length b <= 1024)%nat ->
  wbuf_cells m Fp [].
Proof.
  intros m Fp b u j H1 H2 H3 L. pose proof (cb_merge2 _ _ _ _ _ _ H2 H3) as H4.
  replace (length b + (1024 - length b))%nat with 1024%nat in H4 by lia.
  pose proof (rw_cells_bound _ _ _ _ H1) as B1. cbn [cells_size csize] in B1.
  eapply wbuf_of_parts; [exact H1 | apply cb_empty; lia |].
  cbn [length]. rewrite Z.add_0_r. exact H4.
Qed.

(** after the memcpy: [s] appended *)
Lemma wbuf_append : forall m Fp b s u j,
  rw_cells usegs m (Fp + 232) [CB 8 u] -> rw_cells usegs m (Fp + 240) [CB (length b) (to_bytes b)] ->
  rw_cells usegs m (Fp + 240 + Z.of_nat (length b)) [CB (length s) (to_bytes s)] ->
  rw_cells usegs m (Fp + 240 + Z.of_nat (length b) + Z.of_nat (length s)) [CB (1024 - length b - length s) j] ->
  wbuf_cells m Fp (b ++ s).
Proof.
  intros m Fp b s u j H1 H2 H3 H4. pose proof (cb_merge2 _ _ _ _ _ _ H2 H3) as H5.
  unfold to_bytes in H5. rewrite <- map_app in H5. rewrite <- length_app in H5.
  eapply wbuf_of_parts; [exact H1 | exact H5 |].
  rewrite length_app. replace (Fp + 240 + Z.of_nat (length b + length s))
    with (Fp + 240 + Z.of_nat (length b) + Z.of_nat (length s)) by lia.
  replace (1024 - (length b + length s))%nat with (1024 - length b - length s)%nat by lia. exact H4.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Definition fwrite_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd lk : Z) (f : mfile) (lo : Z) (canary : word) (m : mem) (st : GSt)
    : (Z * mfile) -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (fst r)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - FWRITE_STACK, bv_unsigned sp); (Fp, Fp + 1264)] m m' /\ wmono usegs m m'
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ ssp_cells m' canary /\ gs_p st' = gs_p st
    /\ snd r = mf_with_buf (mf_buf (snd r)) f /\ wfile_st m' Fp fd lk (mf_buf (snd r)).

Section FwriteProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (f : mfile) (Fp fd lk : Z) (s : list Z) (S lo : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation b := (mf_buf f).
  Notation POST := (fwrite_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk f lo canary m0 st).

  Hypothesis FFD : mf_fd f = fd.
  Hypothesis LK : lk = -1.
  Hypothesis WF0 : wfile_st m0 Fp fd lk b.
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis LO : lo <= usp - FWRITE_STACK.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.
  Hypothesis SSP0 : ssp_cells m0 canary.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SRC0 : bytes_at usegs m0 S (to_bytes s).
  Hypothesis S0 : 0 <= S < 2 ^ 64.
  Hypothesis Shi : S + zlen s <= 2 ^ 64.
  Hypothesis SEPS : s = [] \/ ((S + zlen s <= lo \/ usp <= S) /\ (S + zlen s <= Fp \/ Fp + 1264 <= S)).
  Hypothesis LENS : zlen b + zlen s <= 2 ^ 26.
  Hypothesis SPHI : usp < 2 ^ 64.

  Lemma fwrite_main : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fwrite f s) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 1) (wz (zlen s)) (wz Fp) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fwrite)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof SSP0 as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (munch_refl [(usp - 176, usp); (Fp, Fp + 232)] m0) as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof LO as LO'; unfold FWRITE_STACK, WVF_DEPTH in LO'.
    pose proof ST0 as ST; pose proof MI0 as MI.
    subst lk. unfold zlen in *.
    pose proof (length_to_bytes s) as LTB.
    assert (WB : (length b <= 1024)%nat /\ wbuf_cells m0 Fp b /\
                 ((rw_cells usegs m0 Fp (ffile_cells Fp (wz 4) 0 0 0 0 0 fd (wz 0) (-1) (-1)) /\ b = [])
                  \/ rw_cells usegs m0 Fp (ffile_cells Fp (wz 4) 0 0 (Fp + 1264) (Fp + 240 + Z.of_nat (length b))
                                             (Fp + 240) fd (wz (-1)) (-1) (-1)))).
    { destruct WF0 as [(Eb & FC & junk & BUF) | (BL & FC & WBc)].
      - rewrite Eb. split; [cbn; lia|]. split; [eapply wbuf_fresh; [lia | lia | exact BUF] |].
        left; split; [exact FC | reflexivity].
      - unfold zlen in BL, FC. split; [lia|]. split; [exact WBc|]. right; exact FC. }
    clear WF0.
    destruct WB as (BL & WB & [(FC & Eb) | FC]).
    all: try (assert (LB0 : length b = 0%nat) by (rewrite Eb; reflexivity)).
    all: destruct (wbuf_parts _ _ _ WB) as (u & j & BU & BB & BR); clear WB.
    all: unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    all: pose proof SRC0 as SRC.
    all: fwh_hide BU; fwh_hide BB; fwh_hide BR; fwh_hide SRC.
    all: unfold mg_fwrite; rewrite FFD.
    all: destruct SEPS as [Es | (SEP1 & SEP2)];
      [assert (LS0 : length s = 0%nat) by (rewrite Es; reflexivity) |].
    all: lazymatch goal with |- implM _ (if ?c then _ else _) _ _ _ => destruct c eqn:CMP end; unfold FBUFSIZ in CMP;
      [apply Z.ltb_lt in CMP | apply Z.ltb_ge in CMP]; unfold zlen in CMP.
    all: try (exfalso; lia).
    all: lazymatch goal with
         | |- implM _ (mbind _ _) _ _ _ => apply implM_bind_cps; apply implM_steps
         | |- implM _ (mret _) _ _ _ => apply implM_ret
         end.
    (* fwrite: no FLOCK (lock -1); __fwritex(src, n, f) *)
    all: carve_frame 64%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRW end.
    all: do 13 zstep8.
    all: zstep8. all: br_lit. all: do 3 zstep8.
    all: rewrite ?Z.mul_1_r.
    (* __fwritex: a fresh FILE goes through __towrite *)
    all: carve_frame 64%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -128) _ |- _ => rename H into FRX end.
    all: do 12 zstep8.
    all: zstep8.
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ => br_lit
         | _ => idtac
         end.
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ => idtac
         | _ => if_cases KW; zify_cond KW;
                [ exfalso; rewrite ?unsigned_lit in KW by lia;
                  try (change 18446744073709551615 with (Z.ones 64) in KW; rewrite Z.land_ones, Z.mod_small in KW by lia);
                  lia | ]
         end.
    (* __towrite (fresh FILE): mode |= mode - 1; rpos = rend = 0; wbase = wpos = buf; wend = buf + 1024 *)
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ =>
             do 2 zstep8; do 7 zstep8; br_lit; do 10 zstep8; zstep8; br_lit; do 2 zstep8
         | _ => idtac
         end.
    (* the room left: wend - wpos against n *)
    all: do 3 zstep8.
    all: if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (exfalso; lia).
    (* ---- n does not fit: tail call f->write = __stdio_write(f, src, n) ---- *)
    all: lazymatch goal with
         | CMP : 1024 - _ < _ |- _ =>
             do 13 zstep8; release_frame FRX ST (usp + -64);
             apply evt_done; cbv beta;
             unfold fwh in BU, BB, BR, SRC;
             eapply implM_mono;
               [ eapply stdio_writeF_proof;
                 [ unfold zlength; rewrite ?LB0; cbn [Z.of_nat]; rewrite ?Z.add_0_r;
                   unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC
                 | eapply cb_bytes; eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM |];
                   cbn [disjoint_from cells_size csize]; lia
                 | eapply bytes_at_transport; [exact SRC | exact MU |]; cbn [disjoint_from]; rewrite LTB; lia
                 | reflexivity | reflexivity | reflexivity | exact FD
                 | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold WVF_DEPTH; lia
                 | unfold GLOBALS_TOP; lia | split; [exact GOT | exact GUARD] | assumption | lia | lia
                 | unfold got_ssp; lia | unfold ssp_guard; lia
                 | unfold zlength; lia | unfold zlength; lia | unfold zlength; lia | lia
                 | unfold zlength; lia | right; unfold zlength; lia
                 | right; rewrite unsigned_lit by lia; unfold zlength; lia ]
               | ]
         | _ => idtac
         end.
    (* ... __stdio_write returned n to fwrite *)
    all: lazymatch goal with
         | |- forall (_ : unit) (_ : GSt) (_ : machine_state), _ -> _ =>
             intros u0 st2 ms2 PW;
             destruct PW as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m2 & ->
                             & MUw & WMw & MIw & STw & FCw & SSPw & EPw);
             rewrite unsigned_lit in MUw, STw by lia; unfold WVF_DEPTH in MUw;
             lazymatch type of MUw with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUw WMw end;
             try clear ST; rename STw into ST;
             replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fwrite_unlocked + 0x88)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fwrite_unlocked + 0x88)%Z)) by (apply bv_eq; vm_compute; reflexivity);
             apply implM_ret
         | _ => idtac
         end.
    (* ---- n fits: memcpy to wpos, wpos += n ---- *)
    all: lazymatch goal with
         | CMP : _ <= 1024 - _ |- _ =>
             do 3 zstep8; br_lit; do 3 zstep8;
             unfold fwh in BR; pose proof (cb_len _ _ _ _ BR) as LBR;
             replace (1024 - length b)%nat with (length s + (1024 - length b - length s))%nat in BR, LBR by lia;
             destruct (cb_split2 _ _ _ _ _ BR LBR) as [DST0 REST]; clear BR LBR;
             fwh_hide REST;
             pose proof (rw_cells_transport usegs _ _ _ _ _ DST0 MU WM
                           ltac:(cbn [disjoint_from cells_size csize]; lia)) as DST;
             clear DST0;
             apply (munch_weaken _ [(usp - 176, usp); (Fp, Fp + 232);
                       (Fp + 240 + Z.of_nat (length b), Fp + 240 + Z.of_nat (length b) + Z.of_nat (length s))]) in MU;
               [| intros x Hx; cbn [outside] in *; tauto];
             try (rewrite LB0 in DST, MU; cbn [Z.of_nat] in DST, MU; rewrite ?Z.add_0_r in DST, MU)
         | _ => idtac
         end.
    all: lazymatch goal with
         | CMP : _ <= 1024 - _ |- _ =>
             unfold fwh in SRC;
             eapply evt_cut;
               [ eapply MgU.P.F_fwritex_gen.memcpy_callw with (src := to_bytes s) (junk := firstn (length s) j);
                 [ first [ (eapply bytes_at_transport; [exact SRC | exact MU |]; cbn [disjoint_from]; rewrite LTB; lia)
                         | (rewrite Es; apply bytes_at_nil; lia) ]
                 | rewrite Nat2Z.id; exact LTB | rewrite Nat2Z.id; exact DST | lia | lia | lia | lia | assumption ]
               | ];
             intros msc (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & mc & ->
                         & MUc & WMc & MIc & DSTc & SRCc);
             lazymatch type of MUc with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUc WMc end;
             try clear MUc WMc;
             replace (ret_pc (wz (symaddr (Symbols.Ubsan.s___fwritex + 0x104)%Z))) with (wz (symaddr (Symbols.Ubsan.s___fwritex + 0x104)%Z)) by (apply bv_eq; vm_compute; reflexivity);
             do 13 zstep8; release_frame FRX ST (usp + -64)
         | _ => idtac
         end.
    (* fwrite: k == n, so nmemb *)
    all: rewrite ?Z.add_0_l. all: try unfold zlength.
    all: zstep8. all: zstep8. all: first [if_refl | br_lit].
    all: do 13 zstep8.
    all: release_frame FRW ST (bv_unsigned sp).
    all: lazymatch goal with |- context [Z.land (Z.land ?x 18446744073709551615) ?n] =>
           replace (Z.land (Z.land x 18446744073709551615) n) with n
             by (change (Z.land x 18446744073709551615) with (Z.ones 64);
                 rewrite Z.land_comm, Z.land_ones by lia; symmetry; apply Z.mod_small; lia) end.
    all: unfold fwh in *.
    all: unfold fwrite_post; sys_finish.
    all: try (eapply munch_weaken; [| exact MU]; intros x Hx; unfold FWRITE_STACK, WVF_DEPTH in Hx;
              cbn [outside] in *; repeat split; lia).
    all: try exact SSPw. all: try (split; [exact GOT | exact GUARD]). all: try exact EPw. all: try reflexivity.
    (* the FILE: active, with [] (after the writev) or [b ++ s] (after the memcpy) buffered *)
    all: right; cbn [mf_buf mf_with_buf snd].
    all: split; [unfold zlen; rewrite ?length_app; cbn [length]; lia |].
    all: split.
    all: try (unfold zlen; cbn [length Z.of_nat]; rewrite Z.add_0_r; exact FCw).
    all: try (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; unfold zlen;
              rewrite length_app, Nat2Z.inj_add; rewrite ?LB0; cbn [Z.of_nat]; rewrite ?Z.add_0_l, ?Z.add_assoc;
              exact FC).
    all: lazymatch goal with
         | |- wbuf_cells _ _ [] =>
             eapply wbuf_flush;
               [ eapply (rw_cells_transport usegs); [exact BU | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BR | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | lia ]
         | |- wbuf_cells _ _ (_ ++ _) =>
             rewrite Nat2Z.id in DSTc;
             eapply wbuf_append;
               [ eapply (rw_cells_transport usegs); [exact BU | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | first [exact DSTc | (rewrite LB0; cbn [Z.of_nat]; rewrite Z.add_0_r; exact DSTc)]
               | eapply (rw_cells_transport usegs); [exact REST | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia] ]
         end.
  Qed.

End FwriteProof.

Definition fwrite_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (f : mfile) (Fp fd : Z) (s : list Z) (S lo : Z)
         (canary : word),
    mf_fd f = fd -> wfile_st m Fp fd (-1) (mf_buf f) -> 3 <= fd < 2 ^ 31 ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FWRITE_STACK -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
    0 < Fp -> Fp + 1264 <= lo -> (Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp) ->
    ssp_cells m canary -> mem_inv usegs m ->
    bytes_at usegs m S (to_bytes s) -> 0 <= S < 2 ^ 64 -> S + zlen s <= 2 ^ 64 ->
    (s = [] \/ ((S + zlen s <= lo \/ bv_unsigned sp <= S) /\ (S + zlen s <= Fp \/ Fp + 1264 <= S))) ->
    zlen (mf_buf f) + zlen s <= 2 ^ 26 ->
    a0 = wz S -> a1 = wz 1 -> a2 = wz (zlen s) -> a3 = wz Fp ->
    implM usegs (mg_fwrite f s) st
      (fwrite_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd (-1) f lo canary m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fwrite)) fc None m (seg_rom usegs)).

Theorem fwrite_proof : fwrite_stmt.
Proof.
  unfold fwrite_stmt. intros until canary.
  intros FFD WF FD ST LO GLO Fp0 FPLO FPR SSP MI SRC S0 Shi SEPS LENS -> -> -> ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  eapply fwrite_main; try eassumption; try reflexivity; lia.
Qed.

End WithCeiling.
