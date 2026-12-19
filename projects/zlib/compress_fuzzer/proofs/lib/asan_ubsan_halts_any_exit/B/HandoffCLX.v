(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/HandoffCLX.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 12 of its 273 lines of code are new or changed and 297 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs FX_Layout FX_Exit FX_Stdio_iface I_iodefs X_atexit X_atx X_xdefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanPlanSoundSums.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import HandoffImage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HandoffCLX () := "I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9hs_tid_okK47Corelib4Init9Datatypes4bool01C47Corelib4Init9Datatypes9andb_propC47Corelib4Init9Datatypes4andbI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage7kw_findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP2knK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr01K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7fact_okK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry06C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6x_tidEC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage9seg_rw_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A:HandoffKit2mHK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1N02K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage:kw_find_inC46Stdlib5Lists4List2InI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX25saddr01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS=fact_ok_soundC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS2MrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS7co_knowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S9kentry_okK47Corelib4Init5Logic2ex01C45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26edenotK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A:HandoffKit8hk_kwordC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S6estartC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@word_to_le_bytesC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX4Xenv;clx_u64_litK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z7add_0_lC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_wfK47Corelib4Init5Logic4True01C47Corelib4Init5Logic8eq_ind_rI45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage?seg_rw_ok_soundI47Corelib4Init5Logic5False00C47Corelib4Init5Logic9False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hc_fx : PropExec.FPState := PropExec.fx0.

Fixpoint cells_wfb (cs : list cell) : bool :=
  match cs with
  | [] => true
  | CB n bs :: r => (Nat.eqb (length bs) n && cells_wfb r)%bool
  | _ :: r => cells_wfb r
  end.

Lemma cells_wfb_sound : forall cs, cells_wfb cs = true -> cells_wf cs.
Proof.
  induction cs as [|c r IH]; intros H; [exact I|].
  destruct c; cbn [cells_wfb cells_wf cell_wf] in *;
    try (split; [exact I| exact (IH H)]).
  apply andb_prop in H as [H1 H2]. split; [apply Nat.eqb_eq; exact H1| exact (IH H2)].
Qed.

Fixpoint blist_eqb (xs ys : list byte) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (bv_eqb x y && blist_eqb xs' ys')%bool
  | _, _ => false
  end.

Lemma blist_eqb_eq : forall xs ys, blist_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H; cbn [blist_eqb] in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply bv_eqb_eq in H1. subst y. rewrite (IH ys H2). reflexivity.
Qed.

Definition hs_bytes (ch : acs) (a n : Z) : option (list byte) :=
  match AP.hs_table bsegs (klit_cut a (a + n) (kn ch)) a n with Some zs => Some (map (Z_to_bv 8) zs) | None => None end.

Definition hs_cells (ch : acs) (a : Z) (cs : list cell) : bool :=
  (cells_wfb cs && Z.leb 0 a && Z.leb (a + Z.of_nat (cells_size cs)) (2 ^ 47)
   && match hs_bytes ch a (Z.of_nat (cells_size cs)) with
      | Some bs => blist_eqb (cells_bytes cs) bs
      | None => false
      end)%bool.

Definition hs_rw_cells (ch : acs) (a : Z) (cs : list cell) : bool :=
  (hs_cells ch a cs && seg_rw_ok bsegs a (Z.of_nat (cells_size cs)))%bool.

Definition dec_le (bs : list byte) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 bs.
Definition hs_word (ch : acs) (a : Z) (n : nat) : word :=
  match hs_bytes ch a (Z.of_nat n) with Some bs => Z_to_bv 64 (dec_le bs) | None => Z_to_bv 64 0 end.
Definition hs_blob (ch : acs) (a : Z) (n : nat) : list byte :=
  match hs_bytes ch a (Z.of_nat n) with Some bs => bs | None => [] end.
Definition hs_byte (ch : acs) (a : Z) : byte := nth 0 (hs_blob ch a 1) (Z_to_bv 8 0).

Section Cells.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').

Lemma hi_ro_cells : forall a cs, hs_cells ch a cs = true -> ro_cells bsegs m a cs.
Proof.
  intros a cs H. unfold hs_cells in H.
  apply andb_prop in H as [H Hb]. apply andb_prop in H as [H Hhi]. apply andb_prop in H as [Hwf Hlo].
  apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
  unfold hs_bytes in Hb. destruct (AP.hs_table bsegs (klit_cut a (a + Z.of_nat (cells_size cs)) (kn ch)) a (Z.of_nat (cells_size cs))) as [zs|] eqn:Ht; [|discriminate].
  apply blist_eqb_eq in Hb.
  pose proof (hi_lit_cut bsegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA'
                _ _ a (Z.of_nat (cells_size cs)) zs Ht Hlo ltac:(lia) Hhi) as Hl.
  unfold ro_cells, cells_at. split; [exact (cells_wfb_sound cs Hwf)|]. rewrite Hb. exact Hl.
Qed.

Lemma hi_rw_cells : forall a cs, hs_rw_cells ch a cs = true -> rw_cells bsegs m a cs.
Proof.
  intros a cs H. unfold hs_rw_cells in H. apply andb_prop in H as [H Hs].
  split; [exact (hi_ro_cells a cs H)|].
  exact (proj1 (seg_rw_ok_sound bsegs a (Z.of_nat (cells_size cs)) Hs m)).
Qed.

End Cells.

Definition out_cells (ch : acs) : list cell :=
  file_cells (hs_word ch RSTDOUT 4) 0 0 0 F_STDOUT_WRITE RSTDOUT_BUF 1024 1 (hs_word ch (RSTDOUT + 136) 4) 10
    (hs_blob ch (RSTDOUT + 152) 80).
Definition hs_out_ok (ch : acs) : bool :=
  (hs_rw_cells ch RSTDOUT (out_cells ch) && Z.eqb (Z.land (bv_unsigned (hs_word ch RSTDOUT 4)) 72) 0
   && seg_rw_ok bsegs RSTDOUT_BUF 1024)%bool.

Definition err_wend (ch : acs) : Z := bv_unsigned (hs_word ch (RSTDERR + 32) 8).
Definition err_e (ch : acs) : Z := bv_unsigned (hs_word ch (RSTDERR + 40) 8).
Definition err_cells (ch : acs) : list cell :=
  file_cells (hs_word ch RSTDERR 4) (err_wend ch) (err_e ch) (err_e ch) F_STDIO_WRITE 0x61a9a0 0 2
    (hs_word ch (RSTDERR + 136) 4) 0xffffffff (hs_blob ch (RSTDERR + 152) 80).
Definition hs_err_ok (ch : acs) : bool :=
  (hs_rw_cells ch RSTDERR (err_cells ch) && Z.eqb (Z.land (bv_unsigned (hs_word ch RSTDERR 4)) 40) 0
   && (Z.eqb (err_wend ch) 0 || (Z.eqb (err_wend ch) 0x61a9a0 && Z.eqb (err_e ch) 0x61a9a0)) && Z.ltb (err_e ch) (2 ^ 63))%bool.

Section Stdio.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation RWC := (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').

Lemma hi_blob : forall a (n : nat), seg_rw_ok bsegs a (Z.of_nat n) = true -> exists bs, rw_cells bsegs m a [CB n bs].
Proof.
  intros a n H. destruct (seg_rw_ok_sound bsegs a (Z.of_nat n) H m) as [W S].
  destruct (stk_bytes bsegs m a n S) as (bs & Hl & Hb). exists bs.
  split; [split; [split; [exact Hl| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact Hb]|].
  cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

Theorem hi_out : hs_out_ok ch = true -> OUT_repA stdout_init m.
Proof.
  intros H. unfold hs_out_ok in H. apply andb_prop in H as [H Hbuf]. apply andb_prop in H as [Hc Hfl].
  destruct (hi_blob RSTDOUT_BUF 1024 Hbuf) as [bs Hb].
  unfold OUT_repA, stdout_file.
  exists (hs_word ch RSTDOUT 4), (hs_word ch (RSTDOUT + 136) 4), (hs_blob ch (RSTDOUT + 152) 80), bs.
  cbn [so_active so_first so_lbf_nl so_buf stdout_init].
  split; [exact (RWC _ _ Hc)|]. split; [apply Z.eqb_eq; exact Hfl|]. split; [exact Hb|].
  split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros _. reflexivity.
Qed.

Theorem hi_err : hs_err_ok ch = true -> ERR_repA m.
Proof.
  intros H. unfold hs_err_ok in H.
  apply andb_prop in H as [H He]. apply andb_prop in H as [H Hw]. apply andb_prop in H as [Hc Hfl].
  unfold ERR_repA, stderr_wfile0.
  exists (hs_word ch RSTDERR 4), (hs_word ch (RSTDERR + 136) 4), (err_e ch), (err_wend ch), (hs_blob ch (RSTDERR + 152) 80).
  split; [exact (RWC _ _ Hc)|]. split; [apply Z.eqb_eq; exact Hfl|].
  split.
  - apply orb_prop in Hw as [Hw|Hw]; [left; apply Z.eqb_eq; exact Hw|].
    apply andb_prop in Hw as [H1 H2]. right. split; apply Z.eqb_eq; assumption.
  - apply Z.ltb_lt in He. unfold err_e in *. pose proof (u64_range (hs_word ch (RSTDERR + 40) 8)). lia.
Qed.

End Stdio.

Definition x_tidE (ch : acs) : expr := match kw_find (kn ch) (ELit 0) 0x5fa1f0 4 with Some v => v | None => ELit 0 end.
Definition hs_tid_ok (ch : acs) : bool :=
  (match kw_find (kn ch) (ELit 0) 0x5fa1f0 4 with Some _ => true | None => false end
   && fact_ok (kn ch) (KRange (x_tidE ch) 1 (2 ^ 31 - 1)) && seg_rw_ok bsegs 0x5fa1f0 4)%bool.
Definition x_atexit (ch : acs) : list cell :=
  [C1 (Z_to_bv 8 0); CB 3 (hs_blob ch 0x61a2e9 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1); CB 4 (hs_blob ch 0x61a2f4 4);
   C8 (Z_to_bv 64 0x61a300); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0xadc90)].
Definition x_libc (ch : acs) : list cell :=
  [C1 (hs_byte ch 0x61a528); C1 (hs_byte ch 0x61a529); C1 (hs_byte ch 0x61a52a); C1 (Z_to_bv 8 0); C4 (hs_word ch 0x61a52c 4)].
Definition x_stdin (ch : acs) : list cell :=
  [CB 8 (hs_blob ch 0xc2b90 8); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 16 (hs_blob ch 0xc2ba8 16); C8 (Z_to_bv 64 0);
   CB 8 (hs_blob ch 0xc2bc0 8); C8 (Z_to_bv 64 0); CB 76 (hs_blob ch 0xc2bd0 76); C4 (Z_to_bv 64 0xffffffff);
   CB 88 (hs_blob ch 0xc2c20 88)].
Fixpoint hs_gds (ch : acs) (a : Z) (gs : list gdesc) : bool :=
  match gs with
  | [] => true
  | g :: gs' => (hs_cells ch a (gd_cells g) && hs_gds ch (a + 64) gs')%bool
  end.

Definition hs_xenv_ok (ch : acs) : bool :=
  (hs_tid_ok ch
   && (hs_rw_cells ch 0x61a2e8 (x_atexit ch)
       && hs_rw_cells ch TR_LATCH [C1 (Z_to_bv 8 0)] && hs_rw_cells ch IN_CB [C1 (Z_to_bv 8 0)]
       && hs_rw_cells ch ATX_F1 [C8 (hs_word ch ATX_F1 8)] && hs_rw_cells ch ATX_A1 [C8 (hs_word ch ATX_A1 8)])
   && hs_rw_cells ch 0x61a408 [C8 (Z_to_bv 64 0x743cc)]
   && hs_rw_cells ch 0x61a508 [C4 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0x61a528 (x_libc ch)
   && hs_rw_cells ch 0x61a990 [C8 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0xc2a98 [C8 (Z_to_bv 64 0xc29b0)]
   && hs_rw_cells ch 0xc2b88 [C8 (Z_to_bv 64 0xc2aa0)]
   && hs_rw_cells ch 0xc2b90 (x_stdin ch) && hs_rw_cells ch 0xc2c78 [C8 (Z_to_bv 64 0xc2b90)]
   && hs_gds ch 0xc2cb0 asan_gds
   && negb (Z.eqb (bv_unsigned (hs_word ch 0xc3c00 8)) 0) && hs_rw_cells ch 0xc3c00 [C8 (hs_word ch 0xc3c00 8)]
   && hs_rw_cells ch 0xc3c50 [C1 (Z_to_bv 8 0)]
   && hs_rw_cells ch 0x5f9980 [C1 (hs_byte ch 0x5f9980)] && hs_rw_cells ch 0x5f9981 [C1 (hs_byte ch 0x5f9981)]
   && hs_rw_cells ch 0x5f9982 [C1 (hs_byte ch 0x5f9982)])%bool.

Section Xenv.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation RWC := (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').
#[local] Notation ROC := (hi_ro_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').

Lemma hi_gds : forall gs a, hs_gds ch a gs = true -> gds_at m a gs.
Proof.
  induction gs as [|g gs IH]; intros a H; [exact I|].
  cbn [hs_gds] in H. apply andb_prop in H as [H1 H2]. split; [exact (ROC _ _ H1)| exact (IH _ H2)].
Qed.

Lemma clx_u64_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite u_lit64. unfold two64. apply Z.mod_small. exact Hz. Qed.

Lemma hi_tid : hs_tid_ok ch = true -> exists tid : Z, 1 <= tid < 2 ^ 31 /\ rw_cells bsegs m 0x5fa1f0 [C4 (Z_to_bv 64 tid)].
Proof.
  ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) [] "p%1p%2p'2g0000S10g000JS11g000jp,2chO1g002GS12O3g002gS13g003Jg003hS14g004JS15Q11g005ig007FS16p,2chO1g008^S17g00:=S18O1g00:[S19g00;9S1:Q1:Q1:Q1:g00;^S1;Q1;Q1;Q1;Q1;Q1:Q1:Q1:Q1:Q1;Q1:Q1;Q1;Q1;Q1;Q1;Q1;Q1:g00<CS1<O1O1O1O1O1S1=O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1>g00<hS1?Q1?Q1?Q1?g00=GO1O1O1O1S1@O4S1AQ12g00=fS1Bi201xi211en10112000021012100S1Cg00>FS1DQ16p,2chO1g00?cS1Eg00ADp,2chO1Q19Q1<O1g00B^g00C;S1FQ19Q1:Q1<O1O1S1GQ19Q1;Q1;Q1;Q1;Q1<O1O1O1O1S1HO1S1IO2S1JQ19Q1<O1O2S1KO3O2S1LO2S1Mg00CXg00E7S1NQ1>Q19Q1:Q1:Q1<O1O1S1OO1S1PO3S1Qf0O3g00FNS1RQ10Q11Q1MQ12O3S1SQ10Q11Q1QQ12O3S1TO2Q1RQ1SQ1Tg00Fig00GCS1UQ1UQ1RQ1Rg00GaS1VQ19Q1<O1f0O2S1Wg00H=S1Xf0Q1JO2O2g00HYS1YQ1Ng00J1p,4FULLp,5modelp,2A'O3S1ZQ1>g00KGS1[g00KgS1\g00M>S1]g00NUS1^g00O;S1_Q1:Q1:Q1:Q1:Q1OO1S1`O1O1O1S1aO1S1bf0O2O1g00OYS1cQ1\O1O3O4O2i223tidpB0122S1dO2S1ef0Q1SQ1TQ13Q1CQ1Lf1O3Q1RQ10Q11Q1CQ12O3S1fQ10Q11Q1LQ12O3S1gO2Q1RQ1fQ1gQ1ef0Q1fQ1gQ1AQ14Q15O1g00P9S1hQ14Q15O1f0O2Q10Q14Q15O1Q1Af0O3S1iQ14Q15Q1iQ10Q11Q14Q15Q11f1Q12Q1Bn10112000021012100Q12O3Q10Q11Q1DQ16p,2chO1Q1EQ14Q15Q15f2f0Q17Q18O1i231vn10112000021012300Q19Q1<O1Q1KO3O2Q12O3Q1ei242HrpB1124i252HfpB1125i262HkpB1126f1Q15Q10Q14Q15O1Q1Ag00PSQ15f0O2O3Q10Q11Q12Q12O3Q10Q11Q1DQ16p,2chO1Q1Ef2Q19Q1<O1Q1KO3O2Q12O3g00Q5Q16p,2chO1Q17Q18O1Q1>Q1@f3f2O6g00RUg00Rlg00TMg00UnQ17Q18O1Q1>O2S1jQ1@f3O3Q16p,2chO1O3g00WNQ1Np,1Eg00Y7p,1Ap,4argHp,1Ep,2chp,5modelp,4FULLO6S1kQ16p,2chO1Q1Ef4Q19Q1<O1Q1KO3S1lg00ZUQ1Np,1Ap,3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,1Ep,2chp,1Rp,4FULLp,5modelp,2HCO=f1O7g00\8Q1Np,1EQ1kQ1lO4g00]`Q1UQ1dg00^:S1mQ1bg00^dS1np,1Ef5O2O2S1og00`CS1pQ1RQ1VQ19Q1<O1Q1oO2Q1XQ1oQ1JO2O2Q1YQ1NQ1ZQ1>Q1[Q1\Q1]Q1^Q1bQ1oO2O1Q1cQ1\O1O3O4g00`^S1qQ1GQ1IO2S1rQ1XQ18Q1GO2S1sQ1VQ18Q1IO2Q1XQ18Q1JO2pB1000S1tpB1000S1uQ1VQ18Q1GO2S1vg00aFS1wg00abS1xQ1GQ1If1O3pB0000i272HapB0127S1yQ1vQ1wQ1VQ18Q1JO2pB1000pB1127S1zf1Q1hg00bFg00blQ18Q1GO2O2Q1seS1{O1S1|Q1tQ1UQ1cg00cMS1}O1g00d9S1~Q1}O1g00dYQ1Uf1O2g00e7S20Q1UO1g00eUg00f9S21Q1UO1g00fdS22g00gCS23Q23g00gcS24g00hCS25Q21Q1UO1Q22Q23Q23Q24g00hgS26Q21Q1UO1Q22Q23Q23Q24g00iKS27Q1Ug00j6S28Q1UQ19Q1<O1O2S29g00jYS2:g00k@Q1UQ1<O2S2;O4g00kcS2<O7S2=Q26Q21Q1UO1Q22Q23Q23Q24Q27Q1UQ2;Q2:g00lCQ1Ug00lfS2>Q1UQ28Q1UQ1GO2S2?Q1_Q1HO1O3S2@Q29O3O4Q2<O7O7g00mIS2AQ23O1Q25Q21Q1UO1Q22Q23Q23Q24Q2=Q26Q21Q1UO1Q22Q23Q23Q24Q27Q1UQ2;g00mkS2BQ2@O4Q2<O7O7O8g00nRQ21Q1UO1Q24O2S2Cg00o4f0f2Q1hQ11Q12O2Q10Q11g00off0f2O2Q12O3dg010RQ1UQ18f1O3O4S2Di284__ffpB2128i298__varmappB2129i2:5__witpB212:i2;4__x1pB012;Q1UQ1RQ1WQ1Vf0Q1KO2O2Q1RQ1VQ19Q1<O1f1O2Q1Xf1Q1JO2O2pB1000pB112;f0Q1mQ1bQ1np,1Ef9O2S2EO2f4O2i2<7__arithpB212<i2=6__sat2pB212=i2>6__sat1pB212>pB212=g0111Q1Np,1Ap,3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,<SEGS_in_hullp,7HULL_okp,9argH_highp,1Ep,2chp,1Rp,4FULLp,5modelp,2HCp,2A'p,3HA'Q1jQ1@f5f1OFQ1Vg012MS2Fg012jp,1EQ1jO2S2Gg014OS2HQ1@O1S2IO2Q1FQ1GQ19Q1=O1S2JO2S2KO2g014oS2LQ1NQ1ZQ2Gg016FS2MQ1@Q1np,1Ef6O2O2O4pB1000g017NS2NQ1UQ1mQ1bQ1^Q1bQ18O2O2Q1UQ1VQ2FQ2Ff0Q1>O2Q2IO2Q2KO2Q2LQ1NQ1ZQ2Ff1Q1>O2Q2MQ1@Q1np,1Ef8O2S2OO2S2PO4pB1000i2?1zpB012?f0Q18g017jQ18Q1qQ1GQ19Q1aO1S2QO2Q1sQ1VQ18Q2QO2Q1XQ18Q1FQ1GQ2QO2S2RO2S2SpB1000S2TpB1000Q1vQ1wQ1xQ1GQ2Qf1O3pB0000pB0127Q1vQ1wQ1VQ18Q2RO2pB1000pB1127Q1rQ1uQ1yQ1zQ1|Q1tf4Q1{O1S2UQ2TQ1cQ1}O1Q1~Q1}O1g019NS2VQ1UO1Q20Q1UO1Q25Q21Q1UO1Q22Q23Q23Q24Q26Q21Q1UO1Q22Q23Q23Q24Q27Q1UQ28Q1UQ18O2S2WQ2:Q2WO4Q2<O7Q26Q21Q1UO1Q22Q23Q23Q24Q27Q1UQ2WQ2BQ2>Q1UQ2?Q1bO3O4Q2<O7O7Q2CQ2DpB2128pB2129pB212:Q1RQ1VQ18Q18O2Q2SO2f0pB212<i2@6__sat4pB212@pB212=pB212>pB212=i2A6__sat3pB212ApB212@O2O6Q1VQ2FQ2FQ18Q1>O2S2XQ2IO2Q2KO2Q2LQ1NQ1ZQ2XQ2MQ1@Q1np,1Ef7O2O2O4pB1000Q2NQ1UQ2XQ1UQ1VQ2Ff0Q2IO2Q2KO2Q2LQ1NQ1Zf1Q2MQ1@Q2EO2O4pB1000pB012?f0Q1>g019lQ1>O1O6Q1VQ2FQ1>Q2IO2S2YQ2KO2S2ZQ2LQ1NQ1ZQ1>Q2PO4pB1000Q1pg01:MQ1NQ1ZQ1>Q1[Q1\Q1]Q1^Q1bQ1mQ1bQ2OO2O2S2[O1S2\Q1cQ1\O1O3S2]O4g01;fS2^Q1NQ1ZQ1>Q2Hg01=:Q2]O1O1O4Q1pg01>US2_Q2]O1Q2LQ1NQ1ZQ1>g01?nS2`Q2]O1O4Q1pg01AJQ2\O1Q2_Q1cQ1\O1O1g01BbS2aQ2aO4g01C>S2bg01C\S2cQ1bO1S2dQ2OQ2dQ2LQ1NQ1ZQ1>Q2`Q1[Q1\Q1]f0O1Q1cQ1\O1O3O1O4i2B1bpB012BQ2bQ1~Q2cQ1_Q1`O1O1S2eO1S2fg01D?Q2OO1S2gQ2fQ2LQ1NQ1ZQ1>f0O4i2C1lpB012Cf0g01EQQ2ZQ1VQ2FQ1>Q1PO2S2hQ2KO2S2ig01F<Q1UQ1UQ1VQ1Uf0pB0120Q1VQ1UQ1Ug01FaQ1Vf1f0O2O1i2D1ypB012DpB0120Q2YQ2hg01G?Q1UQ1UQ1UQ1UQ1UQ1UQ2FQ1Uf0pB0120Q1Uf0pB0120Q1Uf0pB0120Q2FQ1UQ1UQ1hQ1Ug01GeQ1UQ1Ug01HHQ2Ff1f0O2O4O2i2E1mpB012Ei2F1npB012FQ1>Q1>Q1hQ1UQ1>O2Q2IQ1Pg01Hlg01IQS2jQ1UQ1UQ1UQ2HQ2HQ1Uf0pB0120Q1Uf0pB0120Q2jQ1hQ1UQ2Hf0O1O2pB0120Q1@Q1PQ1hQ1UQ1PO2O<OBQ2KQ2KQ1hQ1UQ2KO2O<Q1qQ1GQ2JO2Q1sQ1VQ18Q2JO2Q1XQ18Q2KO2pB1000S2kpB1000Q1vQ1wQ1xQ1GQ2Jf1O3pB0000pB0127Q1vQ1wQ1VQ18Q2KO2pB1000pB1127Q1rQ1uQ1yQ1zQ1|Q1tQ2UQ2kQ1cQ1}O1Q1~Q1}O1Q2VQ1UO1Q20Q1UO1Q26Q21Q1UO1Q22Q23Q23Q24Q27Q1Ug01J0Q1UQ28Q1UQ1>O2Q28Q1UQ1PO2O3Q2:Q2>Q1UQ2?Q1_Q1=O1O3O4Q2<O7Q2CQ2DpB2128pB2129pB212:Q2if0pB212<pB212@pB212=pB212>pB212=pB212ApB212@O4O1g01JSQ2eQ2gQ1cQ2eO1O3g01K0Q2eQ2gO2O6Q2[g01KNQ2OO1O6O4g01M3Q2^Q1NQ1ZQ1>Q1PO4g01MNQ1NQ1ZQ1>Q2hO4g01NbQ1NQ1>Q1PfAQ1ZO5O3O4i2G1XpB212GpB212GpB212GO4O4i2H2KrpB212HpB2126pB0124pB0125pB0126pB0123f0O1Q10Q14Q15O1Q1AQ2AQ15O1O3Q10Q11Q1BQ12O3Q10Q11Q1DQ16p,2chO1Q1EQ17Q18O1Q19Q1<O1Q1KO3O2S2lQ12O3Q2NQ11Q2lQ11Q11p-0f0g01PGS2mQ1wn0112B00020000pB0121Q2aQ12f0O6Q2mg01PdQ1ef0O2i2I1HpB212IpB0124pB0125pB0126i2J1on10112J01021112101f0f3f2O3pB2126pB212JpB0124pB0125f1f0O2n2101000010121000000pB212Ii2K2HspB012KpB012If1f0O2n2101000010121000000pB212IpB012Io").
Qed.

Theorem hi_xenv : hs_xenv_ok ch = true -> XENVA m.
Proof.
  intros H. unfold hs_xenv_ok in H.
  apply andb_prop in H as [H H19].
  apply andb_prop in H as [H H18].
  apply andb_prop in H as [H H17].
  apply andb_prop in H as [H H16].
  apply andb_prop in H as [H H15].
  apply andb_prop in H as [H H14].
  apply andb_prop in H as [H H13].
  apply andb_prop in H as [H H12].
  apply andb_prop in H as [H H11].
  apply andb_prop in H as [H H10].
  apply andb_prop in H as [H H9].
  apply andb_prop in H as [H H8].
  apply andb_prop in H as [H H7].
  apply andb_prop in H as [H H6].
  apply andb_prop in H as [H H5].
  apply andb_prop in H as [H H4].
  rename H into H1.
  apply andb_prop in H4 as [H4 H4g]. apply andb_prop in H4 as [H4 H4f]. apply andb_prop in H4 as [H4 H4i]. apply andb_prop in H4 as [H4 H4l].
  unfold XENVA. split; [| exact (RWC _ _ H4i)].
  unfold XCOREA. split; [exact (hi_tid H1)|].
  split; [exists (Z_to_bv 8 0), (hs_blob ch 0x61a2e9 3), (hs_blob ch 0x61a2f4 4); exists AXP1;
          split; [exact (RWC _ _ H4l)|]; split; [exact (RWC _ _ H4)|]; split; [| reflexivity];
          exists (hs_word ch ATX_F1 8), (hs_word ch ATX_A1 8); split; [exact (RWC _ _ H4f)|]; split; [exact (RWC _ _ H4g)| intros HX; discriminate HX]|].
  unfold XRESTA.
  split; [exact (RWC _ _ H5)|]. split; [exact (RWC _ _ H6)|].
  split; [exists (hs_byte ch 0x61a528), (hs_byte ch 0x61a529), (hs_byte ch 0x61a52a), (hs_word ch 0x61a52c 4); exact (RWC _ _ H7)|].
  split; [exact (RWC _ _ H8)|]. split; [exact (RWC _ _ H9)|]. split; [exact (RWC _ _ H10)|].
  split; [unfold stdin_file; exists (hs_blob ch 0xc2b90 8), (hs_blob ch 0xc2ba8 16), (hs_blob ch 0xc2bc0 8), (hs_blob ch 0xc2bd0 76),
                             (hs_blob ch 0xc2c20 88); exact (RWC _ _ H11)|].
  split; [exact (RWC _ _ H12)|].
  split; [exact (hi_gds _ _ H13)|].
  split; [exists (hs_word ch 0xc3c00 8); split; [apply negb_true_iff in H14; apply Z.eqb_neq in H14; exact H14| exact (RWC _ _ H15)]|].
  split; [exact (RWC _ _ H16)|].
  exists (hs_byte ch 0x5f9980), (hs_byte ch 0x5f9981), (hs_byte ch 0x5f9982).
  split; [exact (RWC _ _ H17)| split; [exact (RWC _ _ H18)| exact (RWC _ _ H19)]].
Qed.

End Xenv.

Definition hs_clx_ok (ch : acs) : bool := (hs_out_ok ch && hs_err_ok ch && hs_xenv_ok ch)%bool.

Section Clx.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').

Theorem hi_clx : forall LIB : mem -> Prop, LIB m -> hs_clx_ok ch = true ->
  CLX OUT_repA ERR_repA XENVA LIB stdout_init m.
Proof.
  intros LIB HL H. unfold hs_clx_ok in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  destruct (hi_clx_statics m) as (G & Er & Ss & Tr).
  unfold CLX.
  split; [exact (hi_out A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H1)|].
  split; [exact (hi_err A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H2)|].
  split; [exact (hi_xenv A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H3)|].
  split; [exact HL|]. exact (conj G (conj Er (conj Ss Tr))).
Qed.

End Clx.
