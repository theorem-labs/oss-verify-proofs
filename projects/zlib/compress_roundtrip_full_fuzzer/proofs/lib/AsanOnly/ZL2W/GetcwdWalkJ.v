(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.GetcwdWalkJ (          ,           ;               item 4 /     section 4 /                     item 1): the
    walk of getcwd(B, 2) from ASan's wrapper to the return, for every answer lps gives.  NEW.
    [getcwd_walkJ]: from RtSymsA.s___wrap_getcwd + 0 (the jump to __interceptor_getcwd: its prologue,
    TryAsanInitFromRtl, REAL(getcwd) = musl's getcwd: its VLA and stack-clash      ) to the trap 17 (          's      
    gw14,         , word for word), where the state is at the node NGetcwd B 2; then for each answer of
    ZL2W/JLiftIoGP.gc_ans that RtMSpec.dec_getcwd_rt decodes, the walk back:
    - a refusal (ENOMEM, ENAMETOOLONG, ERANGE): __syscall_ret stores the errno, getcwd answers NULL, the interceptor
      answers NULL;
    - the working directory's string: the kernel's copy into the buffer ([gcw_kwrite]), then musl's test buf[0] = '/'
      (no: errno ENOENT and NULL), and on '/' the interceptor's internal_strlen and WRITE_RANGE over the 2 bytes (the
      quick check over two shadow words, the byte-exact check, __asan_region_is_poisoned by [rip_stmt]); the answer
      is the buffer.
    Every path checks getcwd's canary.  The post [gcw_post] is DiagIoIfaceJG.getcwd_implJ's without ART (the J proof,
    ZL2W/DiagIoJG, gives ART by af_frame).  The runtime cells after the kernel's copy (m2s cells, the quick-check
    words, the shadow bytes) come from the hypothesis [HM2], which the J proof discharges from ART at the new memory.
    The buffer lies apart from the errno cell and the canary (getcwd_implJ's pre,           ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtSymsA
  Core.ZL2W.RtM2FileDefs AsanOnly.ZL2W.RtM2FileDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIoG AsanOnly.ZL2W.JLiftIoGP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
(* lia keeps its div / mod support (team-lead     section 1: AsanPlanSound, loaded through RT_rep, leaves the flag false) *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation asegs := RtImageA.rta_psegs.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* one step; a store of a literal word is first written as le8 (the walks' form), then the cells are updated *)
Local Ltac st := step;
  try (lazymatch goal with |- context [Z_to_le_bytes 8 ?x] => change (Z_to_le_bytes 8 x) with (le8 (Z_to_bv 64 x)) end);
  try mem_after_store.

(* an address sp + (-x) + - y (a register after two sp drops) as sp + (-(x + y)), the carved frames' form *)
Local Ltac normsp := repeat match goal with |- context [(?a + ?b + - ?c)%Z] =>
  lazymatch b with Zneg _ => idtac end; lazymatch c with Zpos _ => idtac end;
  let v := eval vm_compute in (b - c)%Z in replace (a + b + - c)%Z with (a + v)%Z by lia end.

(* a signed compare of two stack addresses that is false (musl getcwd's stack-clash loop test) *)
Local Ltac sgn_lit x := unfold bv_signed; rewrite unsigned_lit by lia; apply bv_swrap_small;
  change (bv_half_modulus 64) with (2^63); lia.
Local Ltac slt_false :=
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_lts (Z_to_bv 64 ?x) (Z_to_bv 64 ?y) then _ else _) _ _ _ _) =>
    let S1 := fresh "S" in let S2 := fresh "S" in let H := fresh "HLT" in
    assert (S1 : bv_signed (Z_to_bv 64 x) = x) by sgn_lit x;
    assert (S2 : bv_signed (Z_to_bv 64 y) = y) by sgn_lit y;
    assert (H : bv_lts (Z_to_bv 64 x) (Z_to_bv 64 y) = false) by (unfold bv_lts; rewrite S1, S2; apply Z.ltb_ge; lia);
    if_false_by H
  end.


(* the kernel's copy of getcwd's 2 bytes into the buffer cell, as a contract for [call] (its post is what post_call
   reads: the state, the footprint, wmono, mem_inv, then the buffer's new cell) *)
Lemma gc_kwrite : forall (R : bvmap 5 word) F pc fc (m : mem) (A : Z) junk (bs : list byte) ro,
  rw_cells asegs m A [CB 2 junk] -> length bs = 2%nat -> mem_inv asegs m ->
  evt asegs (fun ms' => exists m' : mem, ms' = MS R F pc fc None m' ro /\ munch [(A, A + 2)] m m'
                        /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' A [CB 2 bs])
    (MS R F pc fc None (write_to_mem m (wa A) bs) ro).
Proof.
  intros R F pc fc m A junk bs ro H L MI.
  pose proof (rw_cells_bound asegs m A [CB 2 junk] H) as HB. cbn [cells_size csize] in HB.
  apply evt_done. exists (write_to_mem m (wa A) bs). split; [reflexivity|].
  split; [apply munch_write; [apply munch_refl| lia| rewrite ?L; lia| unfold inside; rewrite ?L; cbn; lia]|].
  split; [apply wmono_write, wmono_refl|].
  split; [apply (mem_inv_syswrite asegs m A 2 junk bs MI H); lia|].
  destruct H as [[Hwf Hb] Hw]. cbn [cells_size csize] in Hw.
  split; [split; [cbn; split; [exact L| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; apply bytes_at_write_same; rewrite ?L; lia]|].
  cbn [cells_size csize]. apply wr_at_write. exact Hw.
Qed.

(* the pc after the trap: pc + 4 as one literal *)
Local Ltac pcnorm := lazymatch goal with |- context [(Z_to_bv 64 ?x + Z_to_bv 64 ?y)%bv] =>
  let v := eval vm_compute in (x + y)%Z in
  replace (Z_to_bv 64 x + Z_to_bv 64 y)%bv with (Z_to_bv 64 v) by (apply bv_eq; vm_compute; reflexivity) end.

(* the walk back for a refusal (nret of -e at musl getcwd's trap): __syscall_ret stores the errno, getcwd checks its
   canary and answers NULL, the interceptor answers NULL *)
(* a branch on a closed condition: compute it *)
Local Ltac if_lit := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  let v := eval vm_compute in c in
  lazymatch v with
  | true => replace c with true by (vm_compute; reflexivity)
  | false => replace c with false by (vm_compute; reflexivity)
  end; cbv_concl_iota end.

(* a branch on the equality of two words whose values lia tells apart *)
Local Ltac if_neq := lazymatch goal with
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let H := fresh "NE" in
      assert (H : bv_eqb x y = false) by (unfold bv_eqb; rewrite ?unsigned_lit by lia; apply Z.eqb_neq; lia);
      rewrite H; cbn [negb]; cbv_concl_iota
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let H := fresh "NE" in
      assert (H : bv_eqb x y = false) by (unfold bv_eqb; rewrite ?unsigned_lit by lia; apply Z.eqb_neq; lia);
      rewrite H; cbv_concl_iota
  end.

(* a branch on an unsigned compare that lia decides *)
Local Ltac if_ltu := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu ?x ?y then _ else _) _ _ _ _) =>
  first [ let H := fresh "LT" in
          assert (H : bv_ltu x y = false) by (unfold bv_ltu; rewrite ?unsigned_lit by lia; apply Z.ltb_ge; lia);
          rewrite H; cbv_concl_iota
        | let H := fresh "LT" in
          assert (H : bv_ltu x y = true) by (unfold bv_ltu; rewrite ?unsigned_lit by lia; apply Z.ltb_lt; lia);
          rewrite H; cbv_concl_iota ] end.

(* a branch on the equality of two words that lia shows equal *)
Local Ltac if_eqt := lazymatch goal with
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let H := fresh "EQ" in
      assert (H : bv_eqb x y = true) by (unfold bv_eqb; rewrite ?unsigned_lit by lia; apply Z.eqb_eq; lia);
      rewrite H; cbn [negb]; cbv_concl_iota
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let H := fresh "EQ" in
      assert (H : bv_eqb x y = true) by (unfold bv_eqb; rewrite ?unsigned_lit by lia; apply Z.eqb_eq; lia);
      rewrite H; cbv_concl_iota
  end.

(* the interceptor's epilogue from + 0xb8 (its frames released) and the return *)
Local Ltac gc_icpt_ret FRx FRb FRt ST sp :=
  step; release_frame FRx ST (sp + -2032);
  do 7 step; step; release_frame FRb ST (sp + -56); release_frame FRt ST sp; step.

(* one step at a branch: whichever arm the facts decide *)
Local Ltac sb := step; try (first [if_lit | if_false | if_true]).

(* musl getcwd's canary check and return (pc at getcwd + 0xcc), then the interceptor's return on NULL *)
Local Ltac gc_ret_null FRp FRg FRx FRb FRt ST sp :=
  do 2 step; sb;
  do 2 step; release_frame FRp ST (sp + -2176);
  do 5 step; step; release_frame FRg ST (sp + -2128); step;
  sb; sb;
  step; release_frame FRx ST (sp + -2032);
  do 7 step; step; release_frame FRb ST (sp + -56); release_frame FRt ST sp; step.

Local Ltac gc_err_tail FRp FRg FRx FRb FRt ST sp :=
  change (nret ?x ?y) with (nretA x y); unfold efferr, eff0, errno_ret;
  rewrite nretA_MSsvc, mkR_set_a0; pcnorm;
  do 3 step; step; if_false; step; st; st; step; step; do 3 step; st; do 5 step; step; if_true;
  do 2 step; do 2 step; step; if_false;
  do 2 step; release_frame FRp ST (sp + -2176);
  do 5 step; step; release_frame FRg ST (sp + -2128); step;
  step; if_false; step; if_true;
  step; release_frame FRx ST (sp + -2032);
  do 7 step; step; release_frame FRb ST (sp + -56); release_frame FRt ST sp; step.

(* the flag of the byte-exact check: zero -> the interceptor's epilogue; nonzero -> __asan_region_is_poisoned over
   the 2 bytes (rip_stmt: no byte is poisoned, so 0), then the epilogue *)
Local Ltac gc_flag K3 RIP AC1 RO1 M2SK FRx FRb FRt ST sp :=
  step; step; if_cases K3;
  [ gc_icpt_ret FRx FRb FRt ST sp
  | step; step;
    assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2128)) = sp + -2128) by (apply unsigned_lit; lia);
    call RIP;
    [ reflexivity | reflexivity | exact AC1 | lia | exact (proj1 (RO1 ltac:(lia))) | exact M2SK
    | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; lia | assumption
    | assumption
    | lazymatch goal with P : stk asegs _ _ _ |- _ => rewrite ?unsigned_lit in P by lia; try rename P into ST end;
      sb; do 2 step; gc_icpt_ret FRx FRb FRt ST sp ] ].

(** the walk's post at an answer decoded as [a]: getcwd_implJ's post without ART *)
Definition gcw_post (sp lo B : Z) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (a : bool)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (x : word) (res : Z) (jk' : list byte),
    ret_stF ra (Z_to_bv 64 sp) gp (Z_to_bv 64 TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 res) m' ms'
    /\ munch [(sp - RT_STACK, sp); (ERRNO_A, ERRNO_A + 4); (B, B + 2)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
    /\ rw_cells asegs m' ERRNO_A [C4 x] /\ rw_cells asegs m' B [CB 2 jk']
    /\ (res = 0 \/ res = B) /\ (res = 0 -> bv_unsigned x < 2 ^ 31)
    /\ (a = true <-> (res = 0 /\ x = Z_to_bv 64 34)).


(* the end of a path that answers [res] (0 or B); the errno cell holds what the path stored, the buffer some bytes *)
Local Ltac gc_fin B res MU WM :=
  apply evt_done; unfold gcw_post;
  lazymatch goal with
  | BF : rw_cells asegs ?mm B ?cs, ER : rw_cells asegs ?mm _ [C4 ?xv] |- _ =>
      let J := fresh "J" in let BJ := fresh "BJ" in
      destruct (rw_cells_forget asegs mm B cs BF) as (J & BJ); cbn [cells_size csize Nat.add] in BJ;
      exists mm, xv, res, J;
      split; [do 16 eexists; reflexivity|];
      split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|];
      split; [exact ER|]; split; [exact BJ|]
  end.

(* NULL: the errno value is a literal below 2^31; the act's bool is "ERANGE" *)
Local Ltac gc_fin_null B MU WM :=
  gc_fin B 0 MU WM;
  split; [left; reflexivity|]; split; [intros _; vm_compute; reflexivity|];
  first [ split; [intros HH; discriminate HH| intros [_ HH]; apply (f_equal bv_unsigned) in HH; vm_compute in HH; discriminate HH]
        | split; [intros _; split; [reflexivity| apply bv_eq; vm_compute; reflexivity]| intros _; reflexivity] ].

(* the buffer: B is not 0, the act's bool is false *)
Local Ltac gc_fin_buf B MU WM :=
  gc_fin B B MU WM;
  split; [right; reflexivity|]; split; [intros HH; lia|];
  split; [intros HH; discriminate HH| intros [HH _]; lia].

(* the act's bool at a refusal: the decode computes *)
Local Ltac gc_dec_err Hdec :=
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_getcwd_rt in Hdec; vm_compute in
    Hdec; injection Hdec as <-.

(* the act's bool at a string: dec_read decodes data (a refusal is not a write), so false *)
Local Ltac gc_dec_data Hdec :=
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_getcwd_rt in Hdec;
  lazymatch type of Hdec with context
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read ?b ?c ?r] =>
    let DR := fresh "DR" in
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read b c r) as
      [[ee|bs]|] eqn:DR;
    [ apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read_Some in DR; [|
      lia];
      let DE := fresh "DE" in destruct DR as [DE _]; exfalso; unfold efferr, eff0, errno_ret in DE; discriminate DE
    | injection Hdec as <-
    | discriminate Hdec ] end.
(*            (team-lead     item 4): gc_err_tail in two parts, so that the three refusals share one walk.
   - gc_err_pre: from the trap to the return of __syscall_ret (getcwd + 0x7c); it stores the errno, and after a store
     the memory is a fresh variable (gen_mem), so after it the only fact that depends on the errno is its cell;
   - gc_err_gen: that cell's value becomes a variable, with the two facts the post asks of it (below 2^31; the act's
     bool is true iff it is ERANGE), read off the decode first;
   - gc_err_post: from getcwd + 0x7c to the interceptor's return (gc_err_tail from its 5th line on);
   - gcw_by_names (Ltac2): the other two refusals apply the shared tail by NAME (see below). *)
Local Ltac gc_err_pre sp :=
  change (nret ?x ?y) with (nretA x y); unfold efferr, eff0, errno_ret;
  rewrite nretA_MSsvc, mkR_set_a0; pcnorm;
  do 3 step; step; if_false; step; st; st; step; step; do 3 step; st; do 5 step.

Local Ltac gc_err_gen B a Hdec :=
  lazymatch goal with
  | BF : rw_cells asegs ?mm B _, ER : rw_cells asegs ?mm _ [C4 ?xv] |- _ =>
      assert (XRJ6 : bv_unsigned xv < 2 ^ 31) by (vm_compute; reflexivity);
      assert (XAJ6 : a = true <-> (0 = 0 /\ xv = Z_to_bv 64 34))
        by (gc_dec_err Hdec;
            first [ split; [intros HH; discriminate HH| intros [_ HH]; apply (f_equal bv_unsigned) in HH; vm_compute in HH; discriminate HH]
                  | split; [intros _; split; [reflexivity| apply bv_eq; vm_compute; reflexivity]| intros _; reflexivity] ]);
      clear Hdec;
      set (XVJ6 := xv) in *; clearbody XVJ6
  end.


Local Ltac gc_err_post FRp FRg FRx FRb FRt ST sp :=
  step; if_true;
  do 2 step; do 2 step; step; if_false;
  do 2 step; release_frame FRp ST (sp + -2176);
  do 5 step; step; release_frame FRg ST (sp + -2128); step;
  step; if_false; step; if_true;
  step; release_frame FRx ST (sp + -2032);
  do 7 step; step; release_frame FRb ST (sp + -56); release_frame FRt ST sp; step.

(*           : the shared tail gcw_refusal_tail (abstract, in the first refusal) is quantified over that refusal's
   whole context.  The other two refusals reach the same context, with the same names (the same walk), so each binder
   is given the hypothesis of its own name: no unification search over the context (an eapply ...; eassumption made
   the file slower than three walks).  Ltac2 for the binder names; the proof mode is set back to Ltac1 at once. *)
From Ltac2 Require Import Ltac2.
(* the context holds local definitions (the walk's let-bound cell handles), so the lemma's type has let binders:
   each is passed over by substituting its value (no argument), each product binder gets its hypothesis *)
Ltac2 rec gcw_args (t : constr) (ty : constr) : constr :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.Prod b body =>
      match Constr.Binder.name b with
      | Some id =>
          let h := Control.hyp id in
          gcw_args (Constr.Unsafe.make (Constr.Unsafe.App t [| h |])) (Constr.Unsafe.substnl [h] 0 body)
      | None => t
      end
  | Constr.Unsafe.LetIn _ v body => gcw_args t (Constr.Unsafe.substnl [v] 0 body)
  | _ => t
  end.
Ltac2 gcw_by_names (t : constr) : constr := gcw_args t (Constr.type t).
Set Default Proof Mode "Classic".

Section GetcwdWalkJ.
Hypothesis RIP : rip_stmt.

Lemma getcwd_walkJ : forall (sp B : Z) (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo : Z) (g errv : word) (jk : list byte),
  stk asegs m lo sp -> SEGTOP_A <= lo -> kHighShadowEnd + 8 <= lo -> lo + RT_STACK <= sp -> sp < 2^47 ->
  0 < B /\ B + 2 <= 2^47 ->
  rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m (symaddr (RtSymsA.s__ZN14__interception11real_getcwdE + 0x0)) [C8 (Z_to_bv 64 (symaddr (RtSymsA.s_getcwd + 0x0)))] ->
  ro_cells asegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] -> ro_cells asegs m SSP_GUARD [C8 g] ->
  mem_inv asegs m ->
  rw_cells asegs m ERRNO_A [C4 errv] -> rw_cells asegs m B [CB 2 jk] -> (B + 2 <= lo \/ sp <= B) ->
  (B + 2 <= ERRNO_A \/ ERRNO_A + 4 <= B) -> (B + 2 <= SSP_GUARD \/ SSP_GUARD + 8 <= B) ->
  (forall m', munch [(sp - RT_STACK, sp); (ERRNO_A, ERRNO_A + 4); (B, B + 2)] m m' -> wmono asegs m m' ->
     m2s_cells m' /\ chk_ok m' B 2) ->
  evt asegs (fun ms1 => at_node asegs (NGetcwd B 2) ms1 /\
      forall rsp a, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_getcwd_rt B rsp = Some
        a ->
        JLiftIoGP.gc_ans B 2 rsp ->
        evt asegs (gcw_post sp lo B ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m a) (nret ms1 rsp))
    (entry_st ra (Z_to_bv 64 sp) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 B) (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsA.rta_fcallee_pc
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFGetcwd) m).
Proof using RIP.
  intros until jk. intros ST LO0 LOK LO UT HB AI RR G1 G2 MI ERR BUF BLO BER BSSP HM2.
  unfold ERRNO_A, TP_A in *.
  lazymatch type of ERR with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in ERR end.
  unfold entry_st, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsA.rta_fcallee_pc.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - RT_STACK, sp); (ERRNO_A, ERRNO_A + 4); (B, B + 2)] m) as MU.
  unfold ERRNO_A, TP_A in MU. lazymatch type of MU with context [(?a, ?b) :: (B, B + 2) :: nil] =>
    let v := eval vm_compute in a in let w := eval vm_compute in b in change a with v in MU; change b with w in MU end.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; unfold RT_STACK, SEGTOP_A in *; lia).
  unfold RT_STACK, SEGTOP_A in *.
  unfold g_asan_inited, GOT_SSP, SSP_GUARD in *.
  assert (EUB : bv_unsigned (Z_to_bv 64 B) = B) by (apply unsigned_lit; lia).
  carve_frame 56%nat ST. rename FR into FRt.
  carve_frame 1976%nat ST. rename FR into FRb.
  do 13 step.
  carve_frame 96%nat ST. rename FR into FRx.
  carve_frame 16%nat ST. rename FR into FRa.
  do 4 st.
  do 5 step.
  step. if_false.
  do 4 step.
  release_frame FRa ST (sp + -2128).
  do 6 step.
  carve_frame 48%nat ST. rename FR into FRg.
  do 8 st.
  do 5 st.
  carve_frame 4096%nat ST. rename FR into FRp.
  step.
  step. if_false.
  do 3 step.
  normsp.
  st.
  step.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_lts (Z_to_bv 64 ?x) (Z_to_bv 64 ?y) then _ else _) _ _ _ _) =>
    assert (S1 : bv_signed (Z_to_bv 64 x) = x); [sgn_lit x|];
    assert (S2 : bv_signed (Z_to_bv 64 y) = y); [sgn_lit y|];
    assert (HLT : bv_lts (Z_to_bv 64 x) (Z_to_bv 64 y) = false); [unfold bv_lts; rewrite S1, S2; apply Z.ltb_ge; lia|] end.
  rewrite HLT. cbv_concl_iota.
  do 2 step.
  step. if_false.
  do 2 step.
  step. if_false.
  do 3 step.
  step_ecall.
  split.
  { cbn [at_node]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    exact (proj2 BUF). }
  intros rsp a Hdec (mo & b & ->). revert Hdec. unfold JLiftIoG.gc_effF.
  (* the three refusals *)
  (*            (    item 4): each refusal walks to the return of __syscall_ret (gc_err_pre) and makes its errno
     cell's value a variable (gc_err_gen); the rest of the walk is proved ONCE, in the first refusal, as the
     auxiliary lemma gcw_refusal_tail (abstract), and the other two apply it *)
  destruct b;
    [intros Hdec; gc_err_pre sp; gc_err_gen B a Hdec;
     abstract (gc_err_post FRp FRg FRx FRb FRt ST sp; gc_fin B 0 MU WM;
               split; [left; reflexivity|]; split; [intros _; exact XRJ6| exact XAJ6]) using gcw_refusal_tail|].
  destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))) eqn:EPM;
    [intros Hdec; gc_err_pre sp; gc_err_gen B a Hdec;
     ltac2:(let t := gcw_by_names constr:(gcw_refusal_tail) in exact $t)|].
  destruct (2 <? Z.of_nat (getcwd_len (m_cwd mo)))%Z eqn:ESZ;
    [intros Hdec; gc_err_pre sp; gc_err_gen B a Hdec;
     ltac2:(let t := gcw_by_names constr:(gcw_refusal_tail) in exact $t)|].
  (* the string: the working directory and its NUL, at most 2 bytes *)
  apply Z.ltb_ge in ESZ. unfold getcwd_len, getcwd_bytes in *.
  assert (EW : forall mm bs, write_to_mem mm (Z_to_bv 64 B) bs = write_to_mem mm (wa (B + Z.of_nat 0)) bs)
    by (intros; unfold wa; rewrite Nat2Z.inj_0, Z.add_0_r; reflexivity).
  destruct (m_cwd mo) as [|c [|c2 cw]] eqn:ECWD; [| | cbn [length] in ESZ; lia]; intros Hdec; gc_dec_data Hdec.
  - (* no name: one NUL byte; musl answers ENOENT *)
    change (nret ?x ?y) with (nretA x y). rewrite nretA_MSsvc_w, mkR_set_a0, apply_mem_delivered. pcnorm.
    cbn [app length] in *. change (Z.of_nat 1) with 1.
    rewrite EW. clear EW.
    mem_after_store.
    do 3 step. sb. step.
    sb. sb.
    step. step. sb.
    step. do 3 step.
    do 3 step. st.
    gc_ret_null FRp FRg FRx FRb FRt ST sp.
    gc_fin_null B MU WM.
  - (* one name byte c and the NUL; ret 2 *)
    clear EW.
    change (nret ?x ?y) with (nretA x y). rewrite nretA_MSsvc_w, mkR_set_a0, apply_mem_delivered. pcnorm.
    cbn [app length] in *. change (Z.of_nat 2) with 2.
    eapply evt_cut; [exact (gc_kwrite _ _ _ _ _ B jk [c; path_nul_byte] _ BUF eq_refl MI)| post_call asegs m0].
    rename x into m1. rename POST into BUF2.
    do 3 step. sb. step.
    sb. sb.
    step. step. step.
    destruct (bv_eqb (zxb c) (Z_to_bv 64 47)) eqn:EC; cbn [negb]; cbv_concl_iota.
    + (* c is a slash: the answer is the buffer *)
      step. if_neq.
      do 2 step. sb.
      do 2 step. release_frame FRp ST (sp + -2176).
      do 5 step. step. release_frame FRg ST (sp + -2128). step.
      sb. step. if_neq.
      unfold bv_eqb in EC. apply Z.eqb_eq in EC. rewrite unsigned_lit in EC by lia.
      do 4 step.
      do 4 step. step. if_neq.
      do 3 step. sb.
      do 2 step.
      do 3 step.
      step. rewrite ?EUB. rewrite (lxor_ones64 B) by lia.
      step.
      if_ltu.
      step. sb.
      destruct (HM2 m1 MU WM) as (M2S1 & AC1 & QW1 & RO1).
      destruct (QW1 ltac:(lia)) as (w1 & w2 & W1 & W2). pose proof M2S1 as M2SK. destruct M2S1 as (GOT & SHC & HMM).
      do 10 step.
      assert (EU1 : bv_unsigned (Z_to_bv 64 (1 + B)) = 1 + B) by (apply unsigned_lit; lia).
      rewrite ?EUB, ?EU1.
      let k := eval vm_compute in (2^64 - 8) in
      assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + B ≫ 3))) k = al8 (shad B))
        by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold al8, shad, SHB;
            rewrite unsigned_lit by (Z.div_mod_to_equations; lia);
            rewrite land_m8' by (Z.div_mod_to_equations; lia); f_equal; f_equal; lia);
      assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (1 + B) ≫ 3))) k = al8 (shad (B + 2 - 1)))
        by (replace (B + 2 - 1) with (1 + B) by lia; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold al8, shad, SHB;
            rewrite unsigned_lit by (Z.div_mod_to_equations; lia);
            rewrite land_m8' by (Z.div_mod_to_equations; lia); f_equal; f_equal; lia).
      rewrite E1, E2. clear E1 E2.
      do 3 step. step.
      if_cases K.
      * (* a shadow word is nonzero: the byte-exact check over the two shadow bytes *)
        assert (EA1 : SHB + B ≫ 3 = shad B) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
        assert (EA2 : SHB + (1 + B) ≫ 3 = shad (B + 2 - 1)).
        { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (B + 2 - 1) with (1 + B) by lia. change (2^3) with 8. lia. }
        rewrite ?EA1, ?EA2.
        pose proof (acc_shadow_bytes m1 B 2 AC1 ltac:(lia) ltac:(lia)) as SB.
        destruct (SB (shad (B + 2 - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
        pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
        assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad B)) = shad B) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
        assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (B + 2 - 1))) = shad (B + 2 - 1))
          by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
        do 6 step. step.
        if_cases K2.
        -- (* one granule: no shadow byte before the last one *)
           gc_flag K3 RIP AC1 RO1 M2SK FRx FRb FRt ST sp; gc_fin_buf B MU WM.
        -- (* two granules: the loop reads the first shadow byte once *)
           zify_cond K2. rewrite ?EUs1, ?EUs2 in K2.
           rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia).
           destruct (SB (shad B)) as (b0 & B0); [unfold shad; Z.div_mod_to_equations; lia|].
           pose proof (ro_C1_of_bytes _ _ _ B0) as C0.
           assert (EUs3 : bv_unsigned (Z_to_bv 64 (shad B + 1)) = shad B + 1)
             by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
           do 3 step. step.
           assert (EQ1 : bv_eqb (Z_to_bv 64 (shad B + 1)) (Z_to_bv 64 (shad (B + 2 - 1))) = true).
           { unfold bv_eqb. rewrite !unsigned_lit by (unfold shad, SHB in *; Z.div_mod_to_equations; lia).
             apply Z.eqb_eq. unfold shad in *. Z.div_mod_to_equations. lia. }
           rewrite EQ1. cbn [negb]. cbv_concl_iota.
           gc_flag K3 RIP AC1 RO1 M2SK FRx FRb FRt ST sp; gc_fin_buf B MU WM.
      * (* both shadow words zero: the interceptor returns the buffer *)
        gc_icpt_ret FRx FRb FRt ST sp.
        gc_fin_buf B MU WM.
    + (* another byte: ENOENT *)
      step. do 3 step. do 3 step. st.
      gc_ret_null FRp FRg FRx FRb FRt ST sp.
      gc_fin_null B MU WM.
Qed.

End GetcwdWalkJ.
