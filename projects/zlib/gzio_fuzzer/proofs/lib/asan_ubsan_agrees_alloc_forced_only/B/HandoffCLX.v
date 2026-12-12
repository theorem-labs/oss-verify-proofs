(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/HandoffCLX.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 12 of its 271 lines of code are new or changed and 299 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/HandoffCLX.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs FX_Layout FX_Exit FX_Stdio_iface I_iodefs X_atexit X_atx X_xdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanPlanSoundSums.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import HandoffKit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import HandoffImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HandoffCLX () := KReplay.lz_vm "##p@I47Corelib4Init5Logic2eq00!s@29Datatypes4bool00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B:HandoffCLX9hs_tid_okK!tQA1C!sF;9andb_prop!sI<4andb!uZ<6option00I:!u\m2AS:AxSymExec33AX24expr!vis<!vi&Image7kw_findC!u>q8AsanPlan2AP2knK!vD~!vD'1!x|,7Numbers7BinNums1Z!sDB2!sD=8positive!sKI1!sKG3!zw<3nat!t7/!sE71!{]B2!x:~7fact_ok!x?~AX26kentry06!#3J{6x_tidEC56Stdlib6ZArith6BinInt1Z3sub!sC=pow!}I~9seg_rw_ok!t3o3Lib6!t-$A5bsegs!#8$73and!#8%3!#8C&x!s@/!|T60!vP<2le!sB>t!u^s4Step8rw_cells!wqpA!y['Kit2mH!}A=list02I!uPr5Cells4cell00K!t'~2C45stdpp9bitvector;definitions7Z_to_bv!#6T=N!#4v=!v<%!#4w2!#?C+!#59<!#<g&1!}7~:!#;Z%_inC4!zt&5Lists4List2InI!#5U~!#5U'0!#6d~!#6d+1!t5~AX25saddr01!#:4q=!#:4&Sound3APS=!#::%_sou!#@_s!t=52Mr!t2~!t2%7co_know!t7r?!wh,!t9$4AX2S9!x}%!#G}4!#8M+1!~sA;bv_unsigne!wEs!zy3edenotK!#:a;1!#9e;>pow_pos_nonneg!#;174True!#:m=:pow!sf9!#4W+:comparison!sp>7!sL%eI!#3n&9micromega:ZM!s1';!s\%!ve$!#N7>list00K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PE!#KN%!stB3Op203!spE!#<-=!v>$!t[F4!sIE7!#<ZC2!uHI5!x\<8B!v^&!sH6!{M-CZ!sT$Checker!#7m%!sX@=!sX0!sR6!{A&4find!#D6{8hk_kword!#JP<add!#7j~!#7j&6estart!tV<6of_na!#H>s3Mem8bytes_atC4ELinuxProcessSemantics?!s<2>Riscv!sE+@word_to_le_!sq$C!#7@66eq_!#WTq!#O~/4Xenv;clx_u64_lit!#6K?!#9\<7add_0_lC!#Hqw8cell!w2$!x7v5wr!t$v!u/%:!u/%size!v8~s_wf!t,y;!t,%!z^%!t0x7cell_wfK!#?~<1!|$88!|$%_rI!#C&?2bv!#b-p!yM'3le4!#7#5;ZifyClasses;rew_iff_rev!sQB5mkrel!u_9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#@^;3na!#@]8!#<z13!#h];3app!#QC69app_nil_r!#[ssMStateC!#U@%_!#IS-!w^75proj1!{|tFrame3stk!#UG}?!#_X'!#?[$!#J375False00!us89!sC$_ind".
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
  file_cells (hs_word ch RSTDERR 4) (err_wend ch) (err_e ch) (err_e ch) F_STDIO_WRITE 0x625420 0 2
    (hs_word ch (RSTDERR + 136) 4) 0xffffffff (hs_blob ch (RSTDERR + 152) 80).
Definition hs_err_ok (ch : acs) : bool :=
  (hs_rw_cells ch RSTDERR (err_cells ch) && Z.eqb (Z.land (bv_unsigned (hs_word ch RSTDERR 4)) 40) 0
   && (Z.eqb (err_wend ch) 0 || (Z.eqb (err_wend ch) 0x625420 && Z.eqb (err_e ch) 0x625420)) && Z.ltb (err_e ch) (2 ^ 63))%bool.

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

Definition x_tidE (ch : acs) : expr := match kw_find (kn ch) (ELit 0) 0x604c70 4 with Some v => v | None => ELit 0 end.
Definition hs_tid_ok (ch : acs) : bool :=
  (match kw_find (kn ch) (ELit 0) 0x604c70 4 with Some _ => true | None => false end
   && fact_ok (kn ch) (KRange (x_tidE ch) 1 (2 ^ 31 - 1)) && seg_rw_ok bsegs 0x604c70 4)%bool.
Definition x_atexit (ch : acs) : list cell :=
  [C1 (Z_to_bv 8 0); CB 3 (hs_blob ch 0x624d69 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1); CB 4 (hs_blob ch 0x624d74 4);
   C8 (Z_to_bv 64 0x624d80); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0xb8220)].
Definition x_libc (ch : acs) : list cell :=
  [C1 (hs_byte ch 0x624fa8); C1 (hs_byte ch 0x624fa9); C1 (hs_byte ch 0x624faa); C1 (Z_to_bv 8 0); C4 (hs_word ch 0x624fac 4)].
Definition x_stdin (ch : acs) : list cell :=
  [CB 8 (hs_blob ch 0xcd218 8); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 16 (hs_blob ch 0xcd230 16); C8 (Z_to_bv 64 0);
   CB 8 (hs_blob ch 0xcd248 8); C8 (Z_to_bv 64 0); CB 76 (hs_blob ch 0xcd258 76); C4 (Z_to_bv 64 0xffffffff);
   CB 88 (hs_blob ch 0xcd2a8 88)].
Fixpoint hs_gds (ch : acs) (a : Z) (gs : list gdesc) : bool :=
  match gs with
  | [] => true
  | g :: gs' => (hs_cells ch a (gd_cells g) && hs_gds ch (a + 64) gs')%bool
  end.

Definition hs_xenv_ok (ch : acs) : bool :=
  (hs_tid_ok ch
   && (hs_rw_cells ch 0x624d68 (x_atexit ch)
       && hs_rw_cells ch TR_LATCH [C1 (Z_to_bv 8 0)] && hs_rw_cells ch IN_CB [C1 (Z_to_bv 8 0)]
       && hs_rw_cells ch ATX_F1 [C8 (hs_word ch ATX_F1 8)] && hs_rw_cells ch ATX_A1 [C8 (hs_word ch ATX_A1 8)])
   && hs_rw_cells ch 0x624e88 [C8 (Z_to_bv 64 0x75b90)]
   && hs_rw_cells ch 0x624f88 [C4 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0x624fa8 (x_libc ch)
   && hs_rw_cells ch 0x625410 [C8 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0xcd120 [C8 (Z_to_bv 64 0xcd038)]
   && hs_rw_cells ch 0xcd210 [C8 (Z_to_bv 64 0xcd128)]
   && hs_rw_cells ch 0xcd218 (x_stdin ch) && hs_rw_cells ch 0xcd300 [C8 (Z_to_bv 64 0xcd218)]
   && hs_gds ch 0xcd330 asan_gds
   && negb (Z.eqb (bv_unsigned (hs_word ch 0xce6c0 8)) 0) && hs_rw_cells ch 0xce6c0 [C8 (hs_word ch 0xce6c0 8)]
   && hs_rw_cells ch 0xce710 [C1 (Z_to_bv 8 0)]
   && hs_rw_cells ch 0x604400 [C1 (hs_byte ch 0x604400)] && hs_rw_cells ch 0x604401 [C1 (hs_byte ch 0x604401)]
   && hs_rw_cells ch 0x604402 [C1 (hs_byte ch 0x604402)])%bool.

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

Lemma hi_tid : hs_tid_ok ch = true -> exists tid : Z, 1 <= tid < 2 ^ 31 /\ rw_cells bsegs m 0x604c70 [C4 (Z_to_bv 64 tid)].
Proof.
  ltac2:(KReplay.run1z (kr_t_HandoffCLX ()) [] "##anp%1p%2p'2g0000S10g000JS11g000jp,2chO1g002MS12O3g002mS13g003Pg003nS14g004PS15Q!s\$65g007XS16!sd,96S17g00:[S18!s8$;9S19g00;WS1:Q!s%'g00<<S1;Q!s%&!s@+!s5/!s>/!sG,g00<aS1<O1!s$OS1=g00=FS1>Q!s%'g00=e!sG,?O4S1@Q12g00>DS1Ai201xi211en10112000021012100S1Bg00>dS1CQ!uw/@GS1Dg00An!s:&Q19Q1<!sB$CNg00CkS1E!s;$:!s>$O1S1F!s6$;!s%-!uT+S1GO1S1HO2S1I!sr'O2S1JO3O2S1KO2S1Lg00DHg00EmS1MQ1=!t-'!t1,NO1S1OO3S1Pf0!xM$GJS1QQ10Q11Q1LQ12O3S1R!s7'P!s7&SO2Q1QQ1RQ1Sg00Geg00H?S1TQ1T!s?$Qg00H]S1U!tk'f0O2S1Vg00I9S1Wf0Q1IO2O2g00IUS1XQ1Mg00K3p,4FULLp,5modelp,2A'O3S1YQ!wq$LOS1Zg00LoS1[g00NLS1\g00OiS1]g00POS1^!y11!uZ$_!vV'`O1S1af0O2!wC$PmS1bQ1[O1O3O4O2i223tidpB0122S1cO2S1df0!u`%Q13Q1BQ1Kf1O3Q!vE,B!v4&e!s7'K!s7&f!vE&eQ1fQ!sn%!s1%@Q14Q15!tQ$QMS1g!s6'f0O2!sl$!s5%Q1@f0O3S1h!s8%Q1h!t2'!s5%1f1Q12Q1A!zJ5!tR$!sT'!zM-Q1D!sd'5f2f0Q17Q18O1i231v!sm2300!x/'Q!yr%!s|&di242HrpB1124i252Hf!s2$5i262Hk!s2$6f1!t4$!uD/g00QgQ15!wG$!tl+2!tz>f2!tP7g00RI!sN/!u:%!{K$?f3f2O6g00Sog00TFg00Umg00WT!sN-O2S1i!sS$O3!so,!t$$Y:Q1Mp,1Eg00Zip,1Ap,4argHp,1E!sO$!z],!zl$O6S1j!u+14!u+0S1kg00\M!s~%Ap,3nx0p,5LIMITp,4SINV!t2+3FS0!t8-1R!{z5HCO=f1O7g00^6!t{&Q1jQ1kO4g00_d!}>$cg00`>S1lQ1ag00`hS1mp,1Ef5O2O2S1ng00bMS1o!zc$!}a+Q1nO2Q1WQ1n!}[&Q!}V$Q!};$Q1ZQ1[Q1\Q1]Q1a!sS$O1Q!|T-g00bhS1pQ1FQ!#4Q$q!st$8Q1FO2S1r!t:$8!sB$!s?'IO2pB1000S1s!s/'t!sN'!s\$ug00cPS1vg00clS1w!t,%f1O3pB0000i272Ha!}p$7S1xQ1uQ1v!si'!t-+!zX$7S1yf1Q1gg00dPg00e6!t7'O2Q1reS1zO1S1{Q1s!vh$bg00eWS1|!}h$fCS1}Q!s3'cQ1Tf1O2g00gAS1~Q1T!s?$g_g00hCS20!s8'hnS21g00iMS22Q22g00imS23g00jMS24Q!sQ&Q21Q!sG$Q!sB$k1S25!sB;US26Q1Tg00l@S27!t|$!#8]'28g00lcS29g00mJ!sC$<O2S2:!wl$mmS2;O7S2<Q!t/9Q!t&$Q2:Q!sh$nM!t8%o0S2=!s?$!t>%FO2S2>Q1^Q1GO1O3S2?Q28O3O4Q2;O7!ze$oSS2@Q22O1Q!u_9Q!tTEg0105S2AQ2?!t%+O8g010\!s^,3O2S2Bg011>f0f2Q1g!#3i$!#6V%1g0120f0f2!#3P%dg012\!u>$8f!z~$S2Ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z;$;!#;J&VQ1Uf0Q1J!yl%!|q/f1!{a$f1!|o&!zZ-;f0Q!}h$Q!}c&9O2S2DO2f4O2i2<7__arith!tH$<i2=6__sat2!s6$=i2>!s6%1!s6$>!s<%g013;!#4&M<SEGS_in_hullp,7HULL_okp,9argH_high!#4OCp,2A'p,3HA'Q!#6g$5f1OFQ1Ug014]S2Eg015:!#4h$iO2S2Fg016eS2GQ1?O1S2!~}$EQ!#A>5:!#AA,O1S2IO1S2JO2S2KO2g017ES2L!#4`%!s}$8bS2MQ1?!vr'6O2O2O4!w=%g019jS2N!w~$!w@%!#50$8!x#%TQ1UQ2EQ2Ef0Q1=O2Q!ti$2KO2Q!t5,Ef!#9L$Q!t708O2S2OO2S2P!t='i2?1z!y@$?f0Q18g01:FQ18Q!#60%9Q1`O1S2QO2Q!#6&'!s4%!#6&$!v1$2QO2S2RO2S2S!#6/%2T!s/%!#5P&w!sN%!#5x+!#5r$!#5o/2R!#5o0Q1qQ1tQ1xQ1yQ1{Q1sf4Q1zO1S2UQ2TQ1bQ1|O1Q!#5V'1<0S2V!}2%!#5R%!~?<!~<@!#3Q$!vN$WQ29Q2W!~B&!s^BWQ2AQ!#4=%>Q1a!#3},Q2BQ2C!}z%!}n%!}e%!}B'8!t>$Q2SO2f0!|^'@!|N%4!s6$@!|N%!|Z/i2A!sH%3!s6$A!sN%O2O6!y=+!t$$=O2S2X!yA8X!y:17!zK/Q!zF%2X!z6+f0!sk6f1!sj&2D!sb,!yk,=g01<NQ1=O1!tf+1=!sn$S2Y!sq$S2Z!ta,1=Q!z_,Q1og01<o!#>1<!|3$2OO2O2S2[O1S2\!#>?+S2]O4g01>NS2^!t--Gg01?hQ2]!}l$4!t4%AIS2_!s:$!t[/g01BhS2`!sS%!sQ&DJQ2\O1Q2_!t:+1g01EhS2aQ2a!tB$FDS2bg01FbS2cQ1aO1S2dQ2OQ2d!uc1`!uJ+f0!#@L/1O4i2B1b!vj$BQ2bQ1}Q2cQ1^Q!#Jc$S2eO1S2fg01GEQ2OO1S2gQ2f!t-/f0O4i2C1l!sl$Cf0g01H]Q2Z!wQ,1!~s$h!wQ&ig01IHQ!#MV%UQ1Tf!x<%0!s4%Q1Tg01ImQ1Uf1!#L'$i2D1y!sJ$D!sP&2YQ2hg01JK!so'!s%-2E!s{0!s18!sJ$!s%$g!t?%K1!tJ+KTQ2E!tJ&4O2i2E1m!s]$Ei2F1n!s1$F!uO$=!se%!#6$&Q1Og01L8g01L]S2j!ta-GQ2G!tY;j!sl&2Gf0O1O2!sI'?Q1O!t/'OO2O<OBQ2KQ2K!sV'KO2O<!#6J%2J!#6B/J!#6B'2K!#EF'2k!#646J!#64@K!#64BQ2UQ2k!#6,2Q!#6$3!#51=g01M<Q!#5q+!vm$7!uo+3Q29!#5N,^Q2I!#HM$!#63%!#5Q92i!#5A&!#57:!#5,/4!|r$M_Q2eQ2gQ1bQ2e!#M<$1N<!s;%O2O6Q2[g01NZ!{v$O6!}B$PEQ!~^/1O!s<%`!}<-h!s9$R:Q!#WE%OfAQ1YO5O3O4i2G1X!tT$G!s+/O4O4i2H2Kr!s6$H!s+$6!wj$4!s+$5!s+$!s8%3!~;%!#Q7-Q2@!s1$!#P}+A!#S/?!#P>&!#Q9/S2l!s[%2NQ11Q2l!sa$1p-0!~I$SeS2mQ1vn0112B0002!y^+1Q2aQ12f0O6Q2mg01TBQ1df0O2i2I1!uD%I!uD5i2J1o!#TJ$J01021112101f0f3f2O3!u{'212J!sc/!}f%n21010000!#Uo%!t[%212Ii2K2Hs!sR$K!s+$I!sXC!sL%o").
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
  split; [exists (Z_to_bv 8 0), (hs_blob ch 0x624d69 3), (hs_blob ch 0x624d74 4); exists AXP1;
          split; [exact (RWC _ _ H4l)|]; split; [exact (RWC _ _ H4)|]; split; [| reflexivity];
          exists (hs_word ch ATX_F1 8), (hs_word ch ATX_A1 8); split; [exact (RWC _ _ H4f)|]; split; [exact (RWC _ _ H4g)| intros HX; discriminate HX]|].
  unfold XRESTA.
  split; [exact (RWC _ _ H5)|]. split; [exact (RWC _ _ H6)|].
  split; [exists (hs_byte ch 0x624fa8), (hs_byte ch 0x624fa9), (hs_byte ch 0x624faa), (hs_word ch 0x624fac 4); exact (RWC _ _ H7)|].
  split; [exact (RWC _ _ H8)|]. split; [exact (RWC _ _ H9)|]. split; [exact (RWC _ _ H10)|].
  split; [unfold stdin_file; exists (hs_blob ch 0xcd218 8), (hs_blob ch 0xcd230 16), (hs_blob ch 0xcd248 8), (hs_blob ch 0xcd258 76),
                             (hs_blob ch 0xcd2a8 88); exact (RWC _ _ H11)|].
  split; [exact (RWC _ _ H12)|].
  split; [exact (hi_gds _ _ H13)|].
  split; [exists (hs_word ch 0xce6c0 8); split; [apply negb_true_iff in H14; apply Z.eqb_neq in H14; exact H14| exact (RWC _ _ H15)]|].
  split; [exact (RWC _ _ H16)|].
  exists (hs_byte ch 0x604400), (hs_byte ch 0x604401), (hs_byte ch 0x604402).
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
