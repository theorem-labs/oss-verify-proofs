(** * W5D.FzSoA — g-residue (           18:xxZ): the open slot FZ_SO of       's A5InstA (l.142): every leaf of the
      harness model keeps the stdout state.  NEW.
    The model's acts at RtMSpecA's effects and zlib ops are built from Spec.Monad's mret / mbind / munr / msys /
    mpick only, and each of those keeps the WHOLE model state on every leaf ([KS]).  So every leaf of rt_fuzz_one
    ends in the state it started from ([FZ_ST_A]); FZ_SO ([FZ_SO_A]) is its ps_so projection.
    - Section Gen: KS of every RtMProg function from KS of the effect record's and the zlib record's acts;
    - Section Inst: those acts are KS at RMSA.reffA and RMSA.rzc_specA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Monad Stdio Canon Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvVprLeafA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)

(** ** 1. Programs that keep the state on every leaf *)
Section KS.
Context {St : Type}.

Definition KS {A} (c : @M St A) : Prop := forall s a s', mleaf c s a s' -> s' = s.

Lemma ks_ret {A} (a : A) : KS (mret a).
Proof. intros s b s' H. exact (proj2 (mleaf_ret a s b s' H)). Qed.

Lemma ks_unr {A} : KS (@munr St A).
Proof. intros s b s' H. destruct (mleaf_munr s b s' H). Qed.

Lemma ks_sys {A} (n : node) (dec : resp -> option A) : KS (msys n dec).
Proof. intros s b s' H. exact (mleaf_msys n dec s b s' H). Qed.

Lemma ks_pick (n : Z) : KS (mpick n).
Proof. intros s b s' H. unfold mleaf, mpick in H. cbn in H. destruct H as [bs H]. inversion H. reflexivity. Qed.

Lemma ks_bind {A B} (c : @M St A) (f : A -> @M St B) : KS c -> (forall a, KS (f a)) -> KS (mbind c f).
Proof.
  intros Hc Hf s b s' H. destruct (mleaf_bind c f s b s' H) as (a & s1 & H1 & H2).
  rewrite (Hf a s1 b s' H2). exact (Hc s a s1 H1).
Qed.
End KS.

Create HintDb ksdb.

(** ** 2. RtMProg's functions, at effects and zlib ops whose acts are KS *)
Section Gen.
Context {St ptr : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Hypothesis KR : forall A (a : A), KS (e_ret e a).
Hypothesis KB : forall A B (c : @M St A) (f : A -> @M St B), KS c -> (forall a, KS (f a)) -> KS (e_bind e c f).
Hypothesis KU : forall A, KS (@e_unr _ _ e A).
Hypothesis KA : forall A, KS (@e_abort _ _ e A).
Hypothesis KM : forall n, KS (e_malloc e n).
Hypothesis KF : forall p, KS (e_free e p).
Hypothesis KO : forall n, KS (e_open e n).
Hypothesis KRd : forall fd b w, KS (e_read e fd b w).
Hypothesis KC : forall fd, KS (e_close e fd).
(*         (v6 harness): the file-mode stream's fstat and getcwd tests (RtMProg's e_fstat / e_getcwd) *)
Hypothesis KFs : forall fd, KS (e_fstat e fd).
Hypothesis KGc : KS (e_getcwd e).
Hypothesis Z1 : forall a b c d, KS (zc_dinit z a b c d).
Hypothesis Z2 : forall d i r f, KS (zc_dcall z d i r f).
Hypothesis Z3 : forall d, KS (zc_dend z d).
Hypothesis Z4 : forall w, KS (zc_iinit z w).
Hypothesis Z5 : forall i b r f, KS (zc_icall z i b r f).
Hypothesis Z6 : forall i, KS (zc_iend z i).
Hypothesis Z7 : forall s r l, KS (zc_compress2 z s r l).
Hypothesis Z8 : forall s r, KS (zc_uncompress2 z s r).

Local Ltac ks := repeat first
  [ apply KR | apply KU | apply KA | apply KM | apply KF | apply KO | apply KRd | apply KC | apply KFs | apply KGc
  | apply Z1 | apply Z2 | apply Z3 | apply Z4 | apply Z5 | apply Z6 | apply Z7 | apply Z8
  | apply KB; [| intros ?]
  | solve [eauto 1 with ksdb]
  | match goal with |- KS (match ?x with _ => _ end) => destruct x end
  | match goal with |- KS (if ?b then _ else _) => destruct b end
  | progress cbv zeta ].

Lemma ks_xmalloc : forall n, KS (xmalloc e n).
Proof. intros n. unfold xmalloc. ks. Qed.
Local Hint Resolve ks_xmalloc : ksdb.

Lemma ks_mchk : forall r a b c, KS (mchk e r a b c).
Proof. intros. unfold mchk. ks. Qed.
Local Hint Resolve ks_mchk : ksdb.

Lemma ks_mexpect_file : forall fuel r q, KS (mexpect_file e z fuel r q).
Proof. intros fuel. induction fuel as [|f IH]; intros r q; cbn [mexpect_file]; ks. Qed.
Local Hint Resolve ks_mexpect_file : ksdb.

Lemma ks_mexpect : forall fuel r q, KS (mexpect e z fuel r q).
Proof. intros. unfold mexpect. ks. Qed.
Local Hint Resolve ks_mexpect : ksdb.

Lemma ks_minflate_call : forall pl fuel r, KS (minflate_call e z pl fuel r).
Proof. intros. unfold minflate_call. ks. Qed.
Local Hint Resolve ks_minflate_call : ksdb.

Lemma ks_minflate_feed : forall pl fuel r rest stall last, KS (minflate_feed e z pl fuel r rest stall last).
Proof. intros pl fuel. induction fuel as [|f IH]; intros; cbn [minflate_feed]; ks. Qed.
Local Hint Resolve ks_minflate_feed : ksdb.

Lemma ks_minflate_drain : forall pl fuel r stall, KS (minflate_drain e z pl fuel r stall).
Proof. intros pl fuel. induction fuel as [|f IH]; intros; cbn [minflate_drain]; ks. Qed.
Local Hint Resolve ks_minflate_drain : ksdb.

Lemma ks_mdloop : forall pl fuel r fl room stall, KS (mdloop e z pl fuel r fl room stall).
Proof. intros pl fuel. induction fuel as [|f IH]; intros; cbn [mdloop]; ks. Qed.
Local Hint Resolve ks_mdloop : ksdb.

Lemma ks_mdeflate_step : forall pl fuel r p fl room, KS (mdeflate_step e z pl fuel r p fl room).
Proof. intros. unfold mdeflate_step. ks. Qed.
Local Hint Resolve ks_mdeflate_step : ksdb.

Lemma ks_mstream_done : forall r total, KS (mstream_done e z r total).
Proof. intros. unfold mstream_done. ks. Qed.
Local Hint Resolve ks_mstream_done : ksdb.

Lemma ks_mrun_init : forall pl, KS (mrun_init e z pl).
Proof. intros. unfold mrun_init. ks. Qed.
Local Hint Resolve ks_mrun_init : ksdb.

Lemma ks_mrun_end : forall r finished, KS (mrun_end e z r finished).
Proof. intros. unfold mrun_end. ks. Qed.
Local Hint Resolve ks_mrun_end : ksdb.

Lemma ks_moneshot : forall pl data, KS (moneshot e z pl data).
Proof. intros. unfold moneshot. ks. Qed.
Local Hint Resolve ks_moneshot : ksdb.

Lemma ks_mmem_loop : forall pl fuel r data off dk finished, KS (mmem_loop e z pl fuel r data off dk finished).
Proof. intros pl fuel. induction fuel as [|f IH]; intros; cbn [mmem_loop]; ks. Qed.
Local Hint Resolve ks_mmem_loop : ksdb.

Lemma ks_mstream_mem : forall pl fuel data, KS (mstream_mem e z pl fuel data).
Proof. intros. unfold mstream_mem. ks. Qed.
Local Hint Resolve ks_mstream_mem : ksdb.

Lemma ks_mfile_loop : forall pl fuel r fd1 rbuf total dk, KS (mfile_loop e z pl fuel r fd1 rbuf total dk).
Proof. intros pl fuel. induction fuel as [|f IH]; intros; cbn [mfile_loop]; ks. Qed.
Local Hint Resolve ks_mfile_loop : ksdb.

Lemma ks_mfile_tail : forall r total, KS (mfile_tail e z r total).
Proof. intros. unfold mfile_tail. ks. Qed.
Local Hint Resolve ks_mfile_tail : ksdb.

Lemma ks_mstream_file : forall pl fuel name, KS (mstream_file e z pl fuel name).
Proof. intros. unfold mstream_file. ks. Qed.
Local Hint Resolve ks_mstream_file : ksdb.

Theorem ks_rt_fuzz_one : forall fuel d, KS (rt_fuzz_one e z fuel d).
Proof using St ptr e z KR KB KU KA KM KF KO KRd KC KFs KGc Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8. intros. unfold rt_fuzz_one. ks. Qed.
End Gen.

(** ** 3. At the ASan model's effects (RMSA.reffA) and zlib ops (RMSA.rzc_specA): every act is KS *)
Section Inst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.

Local Ltac kss := repeat first
  [ apply ks_ret | apply ks_unr | apply ks_sys | apply ks_pick
  | apply ks_bind; [| intros ?]
  | solve [eauto 1 with ksdb]
  | match goal with |- KS (match ?x with _ => _ end) => destruct x end
  | match goal with |- KS (if ?b then _ else _) => destruct b end
  | progress cbv zeta ].

Lemma ks_a_fixed : forall a l, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fixed a l). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fixed. kss. Qed.
Local Hint Resolve ks_a_fixed : ksdb.
Lemma ks_a_grant : forall n, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_grant n). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_grant. kss. Qed.
Local Hint Resolve ks_a_grant : ksdb.
Lemma ks_a_flush : forall mb len, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_flush mb len). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_flush. kss. Qed.
Local Hint Resolve ks_a_flush : ksdb.
Lemma ks_a_unmap : forall mb len, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_unmap mb len). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_unmap. kss. Qed.
Local Hint Resolve ks_a_unmap : ksdb.
Lemma ks_a_release : forall mb len, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_release mb len). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_release. kss. Qed.
Local Hint Resolve ks_a_release : ksdb.
Lemma ks_a_rmap : forall x y, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rmap x y). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rmap. kss. Qed.
Local Hint Resolve ks_a_rmap : ksdb.
Lemma ks_a_refill : KS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_refill. Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_refill. kss. Qed.
Local Hint Resolve ks_a_refill : ksdb.
Lemma ks_a_chunk_table : KS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_chunk_table. Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_chunk_table. kss. Qed.
Local Hint Resolve ks_a_chunk_table : ksdb.
Lemma ks_a_malloc_k : forall n, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k n). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k. kss. Qed.
Local Hint Resolve ks_a_malloc_k : ksdb.
Lemma ks_a_item : KS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item. Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item. kss. Qed.
Local Hint Resolve ks_a_item : ksdb.
Lemma ks_a_items : forall k, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_items k).
Proof. induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_items]; kss. Qed.
Local Hint Resolve ks_a_items : ksdb.
Lemma ks_a_free_k : forall p, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k p). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k. kss. Qed.
Local Hint Resolve ks_a_free_k : ksdb.
Lemma ks_g_malloc_sA : forall n, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA n). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA. kss. Qed.
Local Hint Resolve ks_g_malloc_sA : ksdb.
Lemma ks_g_free_sA : forall p, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA p). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA. kss. Qed.
Local Hint Resolve ks_g_free_sA : ksdb.
Lemma ks_zalloc_sA : forall n, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zalloc_sA n). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zalloc_sA. kss. Qed.
Local Hint Resolve ks_zalloc_sA : ksdb.
Lemma ks_zcalloc_sA : forall n, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA n). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA. kss. Qed.
Local Hint Resolve ks_zcalloc_sA : ksdb.
Lemma ks_try_free_sA : forall p, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA p). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA. kss. Qed.
Local Hint Resolve ks_try_free_sA : ksdb.
Lemma ks_dalloc_sA : forall wb ml, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.dalloc_sA wb ml). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.dalloc_sA. kss. Qed.
Local Hint Resolve ks_dalloc_sA : ksdb.
Lemma ks_dfree_sA : forall b, KS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.dfree_sA b). Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.dfree_sA. kss. Qed.
Local Hint Resolve ks_dfree_sA : ksdb.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation eA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA.

Local Ltac kse := intros; cbn [e_ret e_bind e_unr e_abort e_malloc e_free e_open e_read e_close e_fstat e_getcwd
                               zc_dinit zc_dcall zc_dend zc_iinit zc_icall zc_iend zc_compress2 zc_uncompress2
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA]; kss.

(** every leaf of the harness model ends in its start state *)
Theorem FZ_ST_A : forall fuel d s r s', mleaf (rt_fuzz_one eA zA fuel d) s r s' -> s' = s.
Proof.
  intros fuel d. apply (ks_rt_fuzz_one eA zA).
  (*          the s_* acts unfolded with the record projections; then one goal per sentence *)
  all: intros; cbn [e_ret e_bind e_unr e_abort e_malloc e_free e_open e_read e_close e_fstat e_getcwd
                    zc_dinit zc_dcall zc_dend zc_iinit zc_icall zc_iend zc_compress2 zc_uncompress2
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA
                    RtMSpec.s_open RtMSpec.s_read RtMSpec.s_close RtMSpec.s_fstat RtMSpec.s_getcwd].
  (* 19 goals; the 18th (1.5 s) and 19th (0.4 s) get a sentence each, so every sentence stays under 2 s *)
  1-17: solve [kss].
  1: solve [kss].
  1: solve [kss].
Qed.

(** FZ_SO (A5InstA l.142) *)
Theorem FZ_SO_A : forall fuel d s r s', mleaf (rt_fuzz_one eA zA fuel d) s r s' -> ps_so s' = ps_so s.
Proof. intros fuel d s r s' H. rewrite (FZ_ST_A fuel d s r s' H). reflexivity. Qed.
End Inst.
