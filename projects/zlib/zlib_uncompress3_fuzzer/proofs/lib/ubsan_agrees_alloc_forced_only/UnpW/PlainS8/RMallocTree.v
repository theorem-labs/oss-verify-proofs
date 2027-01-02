(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Export RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocTree () := KReplay.lz_vm "##dsC99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00!vrv3Lib5Frame3ivlC;!t/t4UnpW7PlainS8;R!x&,7CANSEC28rauxv_ok!ut25Logic2ex!v6?bool!sF4!s`%3and!vQ|4Step8rw_cellsC4ELinuxProcessSemantics?!s<23Run<run_segmentsC:!w6~nS84PImg5psegsC8!}FuRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!wR~!wR,:RAUXV_CELLK!~KA2I!~KzCells4cell00K!t2~!t2&1!vvv!#8W%4MM159!s2%Rep2wz!vrB1!~lz3Mem8bytes_at!t2{Arr4u64s!#7J~!#7J::!#7J$listC56Stdlib6ZArith6BinInt1Z3add!#<W=Z02!wD~3le8!t,z8RunConst6SECRET!uw<2le!tQ~!tQ$4ATOP!wH=mul!sC<6of_natC!#@1;length!t'=pow!xM@1!v7>t!#@H~e5munch!t1~me5wmono!#?N+5Lists7ListDef6Forall!#@7>prod00!wD<3snd!#A68or!s]?fstK!#Am:1K!#AM;1!vK~meB!#AN&_transport!#J+~!#J+'D!wM%_disjoint_fromC!#;%~:!u]%size!#9q;3nat!#J^-!sE7!wVw6Common7RunDraw:atop_range!#L:F1C4!~+&9micromega;ZifyClasses;rew_iff_rev!sQB8or_morph!sNB5mkrelC!zs78!t8%fl!siB6mkapp2!{y:q!uLD3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!xa@0!#6,24Znat5Nat2Z9is_nonneg!#6R;>pow_po!sN'!#3B74True!t75!sj+:pow!sf9!tz,:comparison!sp>7!sL%eI!v65:ZM!vA,!s\$!{E$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!t{+7!sQ'0C!su;5eKi!#7]3!#8B,uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr02!stD3Op203K!usA!t8F3!sIE1!t4<!#YN&2!wj<8B!ul&C!zY@CZ!sT$Checker_sound!uR=bool01!#WV9q!yH8!t:-=!t:0C!{1<4fi!tS?pro!#=_~rameB!#LB&!#=_,!t^+!#A903map!#@5<app!#5E=8inj_succK!vV@!#3E/!z_E5Psatz!|J8!sO82!tLN1!#4M?!~1G5!sJF3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import PM01. Import PM01.RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)


Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Definition rimplT {R} (o : mem) (t : Malloc.M R) (s : PState)
           (Q : R -> PState -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP (mrun o t)) s (fun r s' ms' => Q (snd r) s' ms') ms.

Lemma rimplT_ret {R} o (r : R) s Q ms : evt (run_segments psegs rc_inp rc_sp rc_mb) (Q r s) ms -> rimplT o (SRet r) s Q ms.
Proof. intros H. unfold rimplT. rewrite mrun_ret. cbn [membed]. apply implM_ret. exact H. Qed.

Lemma rimplT_peek {R} o p c h (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (pans_mem o p c h)) s Q ms -> rimplT o (SVis (EPeek p c h) k) s Q ms.
Proof. intros H. unfold rimplT. rewrite mrun_peek. exact H. Qed.

Lemma rimplT_undef {R} o w (k : Z -> Malloc.M R) s Q ms : rimplT o (SVis (EUndef w) k) s Q ms.
Proof.
  unfold rimplT. rewrite mrun_vis by exact I. cbn [membed ev_step].
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun _ _ _ => False)); [apply implM_unr|]. intros ? ? ? [].
Qed.

(* [comment removed for export] *)
Lemma rimplT_vis {R} o e (k : Z -> Malloc.M R) s Q1 Q ms :
  match e with EPeek _ _ _ => False | EUndef _ => False | _ => True end ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (ev_step ATOP e) s Q1 ms ->
  (forall z s' ms', Q1 z s' ms' -> rimplT o (k z) s' Q ms') ->
  rimplT o (SVis e k) s Q ms.
Proof.
  intros He H K. unfold rimplT. rewrite mrun_vis by (destruct e; auto). cbn [membed].
  eapply implM_bind; [exact H|]. intros z s' ms' H1. apply (K z s' ms' H1).
Qed.

Lemma rimplT_mono {R} o (t : Malloc.M R) s Q Q' ms :
  rimplT o t s Q ms -> (forall r s' ms', Q r s' ms' -> Q' r s' ms') -> rimplT o t s Q' ms.
Proof. intros H HQ. unfold rimplT in *. eapply implM_mono; [exact H|]. intros [o' r] s' ms'; cbn; auto. Qed.

Lemma rimplT_evt {R} o (t : Malloc.M R) s Q P ms :
  evt (run_segments psegs rc_inp rc_sp rc_mb) P ms -> (forall ms', P ms' -> rimplT o t s Q ms') -> rimplT o t s Q ms.
Proof. intros H K. unfold rimplT in *. eapply implM_evt; eauto. Qed.

(* [comment removed for export] *)
Lemma rimpl_vis_unfold {R} n (k : resp -> itree node R) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (Vis n k) Q ms = evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms1 => at_node (run_segments psegs rc_inp rc_sp rc_mb) n ms1 /\ forall rsp, impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (k rsp) Q (nret ms1 rsp)) ms.
Proof. reflexivity. Qed.

Lemma rimpl_bind_mono {A B C} (t : itree node A) (f1 : A -> itree node B) (f2 : A -> itree node C) Q1 Q2 ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (ITree.bind _ t f1) Q1 ms ->
  (forall r ms', impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (f1 r) Q1 ms' -> impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (f2 r) Q2 ms') ->
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (ITree.bind _ t f2) Q2 ms.
Proof.
  revert ms. induction t as [r|n k IH]; intros ms H K; cbn [ITree.bind] in *.
  - apply K. exact H.
  - rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold. eapply evt_mono; [exact H|].
    intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto.
Qed.

(* [comment removed for export] *)
Lemma rmembed_strel {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : Malloc.M R1) (t2 : Malloc.M R2) :
  strel RR t1 t2 ->
  forall s (Q1 : R1 -> PState -> machine_state -> Prop) (Q2 : R2 -> PState -> machine_state -> Prop) ms,
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP t1) s Q1 ms ->
  (forall r1 r2 s' ms', RR r1 r2 -> Q1 r1 s' ms' -> Q2 r2 s' ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP t2) s Q2 ms.
Proof.
  induction 1 as [r1 r2 Hr | e k1 k2 Hk IH]; intros s Q1 Q2 ms H HQ.
  - cbn [membed] in *. unfold implM, mret in *. cbn in *. eapply evt_mono; [exact H|]. intros ms' H1. eapply HQ; eauto.
  - cbn [membed] in *. unfold implM, mbind in *. unfold ebind in *.
    eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
    + exact H1.
    + eapply IH; [exact H1| exact HQ].
Qed.

Lemma rimplT_strel {R1 R2} (RR : mem * R1 -> R2 -> Prop) o (t1 : Malloc.M R1) (t2 : Malloc.M R2) s Q1 Q2 ms :
  strel RR (mrun o t1) t2 ->
  rimplT o t1 s Q1 ms ->
  (forall o1 r1 r2 s' ms', RR (o1, r1) r2 -> Q1 r1 s' ms' -> Q2 r2 s' ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP t2) s Q2 ms.
Proof.
  intros Hs H HQ. unfold rimplT in H. eapply (rmembed_strel _ _ _ Hs); [exact H|]. intros [o1 r1] r2 s' ms'; cbn; eauto.
Qed.

(* [comment removed for export] *)
Lemma rimplM_membed_steq {R} (t1 t2 : Malloc.M R) s Q ms :
  steq t1 t2 -> implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP t1) s Q ms -> implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP t2) s Q ms.
Proof.
  intros Hs H. apply strel_eq_steq in Hs. eapply (rmembed_strel eq t1 t2 Hs); [exact H|]. intros; subst; auto.
Qed.


Lemma rimplM_membed_sbind {R S} (T : Malloc.M R) (F : R -> Malloc.M S) s Q1 Q ms :
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP T) s Q1 ms ->
  (forall x s' ms', Q1 x s' ms' -> implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP (F x)) s' Q ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (membed ATOP (sbind T F)) s Q ms.
Proof.
  revert s ms. induction T as [x|e k IH]; intros s ms H K.
  - cbn [sbind membed] in *. unfold implM, mret in H. cbn in H. eapply implM_evt; [exact H|]. intros ms' H1. exact (K x s ms' H1).
  - cbn [sbind membed] in *. unfold implM, mbind, ebind in *.
    eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
    + exact H1.
    + eapply IH; [exact H1|exact K].
Qed.

(* [comment removed for export] *)
Lemma rimplT_bind {R S} o (t : Malloc.M R) (f : R -> Malloc.M S) s Q1 Q ms :
  rimplT o t s Q1 ms ->
  (forall r s' ms', Q1 r s' ms' -> rimplT o (f r) s' Q ms') ->
  rimplT o (sbind t f) s Q ms.
Proof.
  unfold rimplT, mrun, prun. revert s ms. induction t as [r|e k IH]; intros s ms H K.
  - cbn [sbind]. cbn [eruns membed] in H. unfold implM, mret in H. cbn in H.
    eapply implM_evt; [exact H|]. intros ms' H1. exact (K r s ms' H1).
  - cbn [sbind eruns]. cbn [eruns] in H. unfold pupd_mem in *. destruct (psel pans_mem o e) as [a|].
    + eapply IH; [exact H|exact K].
    + cbn [membed]. cbn [membed] in H. unfold implM, mbind, ebind in H |- *.
      eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
      * exact H1.
      * eapply IH; [exact H1|exact K].
Qed.

(* [comment removed for export] *)
Lemma rimplT_from_evt {R} o (t : Malloc.M R) s Q ms :
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => rimplT o t s Q ms') ms -> rimplT o t s Q ms.
Proof. intros H. eapply rimplT_evt; [exact H|]. intros ms' H'; exact H'. Qed.
End CANSEC1.
Ltac riprefixT := apply rimplT_from_evt.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC2.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rimplM_msys_ret {A B} n (dec : resp -> option A) (f : A -> B) (P : A -> machine_state -> Prop)
      (s : PState) (Q : B -> PState -> machine_state -> Prop) ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode n dec) (epost P) ms ->
  (forall a ms', P a ms' -> evt (run_segments psegs rc_inp rc_sp rc_mb) (Q (f a) s) ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (mbind (msys n dec) (fun a => mret (f a))) s Q ms.
Proof.
  intros H K. unfold implM, mbind, msys, mret, ebind, enode in *.
  cbn [ITree.bind]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
  destruct (dec rsp) as [a|]; cbn in *.
  - eapply evt_cut; [exact Hk|]. intros ms' HP. cbn in HP. apply K. exact HP.
  - exact Hk.
Qed.


Lemma rimplT_mmap_rw {R} o len (k : Z -> Malloc.M R) s (P : mmap_ans -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NMmap 0 len 3 34) (dec_mmap ATOP len [])) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (mmap_val a)) s Q ms') ->
  rimplT o (SVis (EMmap 0 len PROT_RW (MAP_PRIVATE + MAP_ANON)) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = mmap_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_RW MAP_PRIVATE MAP_ANON Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_mmap_none {R} o len (k : Z -> Malloc.M R) s (P : mmap_ans -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NMmap 0 len 0 34) (dec_mmap_none ATOP len [])) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (mmap_val a)) s Q ms') ->
  rimplT o (SVis (EMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANON)) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = mmap_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_NONE MAP_PRIVATE MAP_ANON Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_mmap_fixed {R} o addr len (k : Z -> Malloc.M R) s (P : fixed_ans -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NMmap addr len 0 50) (dec_mmap_fixed addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (fixed_val addr a)) s Q ms') ->
  rimplT o (SVis (EMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANON + MAP_FIXED)) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = fixed_val addr a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_NONE MAP_PRIVATE MAP_ANON MAP_FIXED Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_munmap {R} o addr len (k : Z -> Malloc.M R) s (P : range_ans -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NMunmap addr len) (dec_munmap addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (range_val a)) s Q ms') ->
  rimplT o (SVis (EMunmap addr len) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = range_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step]. eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_mprotect {R} o addr len prot (k : Z -> Malloc.M R) s (P : range_ans -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NMprotect addr len prot) (dec_mprotect_rw addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (range_val a)) s Q ms') ->
  rimplT o (SVis (EMprotect addr len prot) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = range_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step]. eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_brk0 {R} o (k : Z -> Malloc.M R) s (P : Z -> machine_state -> Prop) Q ms :
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NBrk 0) dec_brk0) (epost P) ms ->
  (forall r ms', P r ms' -> rimplT o (k r) (set_brk_ps r s) Q ms') ->
  rimplT o (SVis (EBrk 0) k) s Q ms.
Proof.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = set_brk_ps z s /\ P z ms')); [exact I| |].
  - cbn [ev_step Z.eqb]. unfold implM, mbind, msys, mupd, mret, ebind, enode in *.
    cbn [ITree.bind]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
    destruct (dec_brk0 rsp) as [a|]; cbn in *; [|exact Hk].
    eapply evt_mono; [exact Hk|]. intros ms' HP. cbn in HP |- *. auto.
  - intros z s' ms' (-> & HP). exact (K z ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_brk {R} o req (k : Z -> Malloc.M R) s (P : brk_ans -> machine_state -> Prop) Q ms :
  req <> 0 ->
  impl (run_segments psegs rc_inp rc_sp rc_mb) (at_node (run_segments psegs rc_inp rc_sp rc_mb)) (enode (NBrk req) (dec_brk (ps_brk s) req)) (epost P) ms ->
  (forall a ms', P a ms' ->
     rimplT o (k (match a with BrkGrown => req | BrkSame => ps_brk s end))
             (match a with BrkGrown => set_brk_ps req s | BrkSame => s end) Q ms') ->
  rimplT o (SVis (EBrk req) k) s Q ms.
Proof.
  intros Hr H K.
  eapply (rimplT_vis o _ k s (fun z s' ms' => exists a, P a ms' /\
            z = match a with BrkGrown => req | BrkSame => ps_brk s end /\
            s' = match a with BrkGrown => set_brk_ps req s | BrkSame => s end)); [exact I| |].
  - cbn [ev_step]. replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hr).
    unfold implM, mbind, msys, mget, mupd, mret, ebind, enode in *.
    cbn [ITree.bind fst snd]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
    destruct (dec_brk (ps_brk s) req rsp) as [a|]; cbn in *; [|exact Hk].
    destruct a; cbn in *; (eapply evt_mono; [exact Hk|]); intros ms' HP; cbn in HP |- *; eexists; eauto.
  - intros z s' ms' (a & HP & -> & ->). exact (K a ms' HP).
Qed.


Lemma rimplT_reach {R} o (t : Malloc.M R) : forall s Q ms,
  rimplT o t s Q ms -> rimplT o t s (fun r s' ms' => Q r s' ms' /\ leaf_of o t r) ms.
Proof.
  induction t as [r|e k IH]; intros s Q ms H.
  - unfold rimplT, implM in *. rewrite mrun_ret in *. cbn [membed] in *. unfold mret in *. cbn in *.
    eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| apply leaf_of_ret].
  - destruct e as [addr|addr len prot flags|addr len|addr len prot|p c h|w].
    5:{ apply rimplT_peek. eapply rimplT_mono; [apply IH; unfold rimplT in H |- *; rewrite mrun_peek in H; exact H|].
        cbn. intros r s' ms' [HQ HL]. split; [exact HQ|]. apply leaf_of_peek. exact HL. }
    5:{ apply rimplT_undef. }
    all: unfold rimplT in H |- *; rewrite mrun_vis in H |- * by exact I; cbn [membed] in H |- *;
         unfold implM, mbind, ebind in H |- *;
         eapply rimpl_bind_mono; [exact H|]; intros [|[z s']] ms' H1; cbn in H1 |- *; [exact H1|];
         pose proof (IH z s' Q ms') as IH1; unfold rimplT, implM in IH1;
         eapply impl_epost_mono; [apply IH1; exact H1|];
         intros [[o1 r] s2] ms2; cbn; intros [HQ HL]; split; [exact HQ| apply (leaf_of_vis o _ k z); [exact I| exact HL]].
Qed.

Lemma rraw_malloc_bridge : forall st s n (o : mem) Q1 Q ms,
  strip st = ps_m s -> s_atop (ps_m s) = ATOP ->        (* [comment removed for export] *)
  rimplT o (malloc st n) s Q1 ms ->
  (forall st' (p : optr) s' ms' (r : option bptr),
     Q1 (st', p) s' ms' -> ptr_rel p r ->
     (forall b, r = Some b -> snd b = fresh_off (strip st') (fst b) n) ->
     Q r (set_m (strip st') s') ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (raw_malloc n) s Q ms.
Proof.
  intros st s n o Q1 Q ms Hst Hat H HQ. unfold raw_malloc.
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun a s1 ms1 => a = s /\ s1 = s /\ ms1 = ms)).
  { apply implM_get. apply evt_done. repeat split; reflexivity. }
  intros s0 s1 ms1 (-> & -> & ->). cbv beta. rewrite Hat.
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun r s' ms' => exists st' p, Q1 (st', p) s' ms' /\ MREL (o, (st', p)) r)).
  { rewrite <- Hst. eapply (rimplT_strel MREL o (malloc st n) (cmalloc (strip st) n) s Q1).
    - unfold mrun. apply malloc_control. apply pans_mem_range.
    - exact H.
    - intros o1 [st' p] [cs c] s' ms' HR H1. exists st', p. split; [exact H1|].
      unfold MREL in *. cbn in *. exact HR. }
  intros [cs c] s' ms' (st' & p & H1 & HR). cbv beta iota.
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun _ s2 ms2 => s2 = set_m cs s' /\ ms2 = ms')).
  { apply implM_upd. apply evt_done. split; reflexivity. }
  intros [] s2 ms2 [-> ->]. apply implM_ret. apply evt_done.
  unfold MREL in HR. cbn in HR. destruct HR as [Hs Hp]. subst cs.
  eapply HQ; [exact H1| |].
  - destruct p as [pf|], c as [c|]; cbn in Hp |- *; try exact Hp.
  - intros b Hb. destruct c as [c|]; [|discriminate]. inversion Hb; subst. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* The auxv [StackLayout.auxv_entries] lays, as mallocng's [__malloc_init]
   scan sees it: the keys are literal, the values other than AT_RANDOM's are
   [vs], and the CONFIG_RSEQ pair is there when [r] (the launch's [la_rseq])
   says so. *)
Definition rauxv_list (vs : list Z) (r : bool) (rnd : Z) : list word :=
  map wz ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43; nth 4 vs 0;
           44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
           16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
           5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
           12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
           31; nth 24 vs 0]
          ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]).

Definition rauxv_ok (m : mem) (B : Z) : Prop :=
  exists av (vs : list Z) (r : bool) rnd,
    rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RAUXV_CELL [C8 (wz av)]
    /\ bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m av (u64s (rauxv_list vs r rnd))
    /\ bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (rnd + 8) (le8 (wz SECRET))
    /\ ATOP <= B /\ B <= av /\ av + 8 * Z.of_nat (length (rauxv_list vs r rnd)) <= 2^64 /\ B <= rnd + 8 /\ rnd + 16 <= 2^64
    /\ 0 <= rnd < 2^64.

Lemma rauxv_ok_weaken : forall m B B', rauxv_ok m B -> ATOP <= B' <= B -> rauxv_ok m B'.
Proof.
  intros m B B' (av & vs & r & rnd & H) HB.
  exists av, vs, r, rnd. repeat (split; [tauto|]). lia.
Qed.

Lemma rauxv_ok_frame : forall m m' B W,
  rauxv_ok m B -> munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' ->
  Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= RAUXV_CELL \/ RAUXV_CELL + 8 <= fst iv)) W ->
  rauxv_ok m' B.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocTree ()) [] "#+q&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000g001YS10g002<S11g002ZS12Q!s%1g003?S13O1O1S14O1S15O1S16O1S17O1S18!sA%9g003dQ10Q11Q15!s;%:O1pB1!t<%4FS1;g004dS1<g005DO1g006eS1=f3f1O2g008bS1>Q1;!s%$>Q1<Q1;O1!s-,>g009<S1?Q1?Q!sP'g009\S1@g00:7S1Ag00;\g00<Ug00>@p,4RCa1!t<$?a!s4/AA!s4+O4S1Bf8g00BaS1Cg00DQS1Dg00E1S1Eg00FUS1Fg00H9S1Gf!v/$g00IeS1HQ1EO1O3S1IO4Q!tV$JES1JQ1Bf8f3g00KiS1Kg00MIS1Lf2f1f0O3S1MO1S1N!sZ$Q!sU&g00OHS1Of0g00OeS1P!vk$S1QO2S1Rg00PCQ1Gg00Qbp,2rcO1!w1%S!tI'SIS1Tg00SeS1U!sI&f6O2!t3$Tf6f3!s2'Q1O!tl$UJS1VQ1Qg00UgS1Wg00VGS1XQ19Q1MO2O1O2S1Y!wg$VgQ1P!y1$!y%&Z!s6$8O1S1[O2S1\O2S1]!t;'Q1R!t</0!sS$!yR$^O2Q1\!sC'g00WDS1_f0!t4$WbS1`f0!sG$O2O2S1a!s/%!s$'i203rndpB0120O2i211r!s3$1O2i222vs!s4$!sP$32av!s4$3g00X>S1bf2f5f4O3g00YaS1cQ1Bf6f5!s7$[DS1dg00[e!ys%O2S1eQ1e!tv+\E!s?%!x1%ff6!u$$\bS1g!u\$fQ1CO2!ug%Q1CQ!x$%hg00]<!s`,!uL%iO2i242i!tn%4f4O3Q1=f7f6O2!|G%!s+/f0!{}<Q!{x1!t{$AQ1Bf:!tQ$I!yz/:f3Q!z41:Q1RQ!yX&!u/$!yN+8!yN+8!yN+!xK'8!xK&!wa2!wZ'!wU'!wO'!u/R;!u/$DQ1EQ1FQ1Gf4O1O1Q!|{+!u6/;f4!uH2;!uH<9!uH+9f4!zZ/4Q1Y!zR0f9!uWOQ1bf6f9f8O3Q!yh%:f9O3Q1dQ!yV-Q1ff:O2Q1i!s^&4!sW%=f;f:!xb;!vKE=!vK36!vK==f6!vK2=!vK<;!v&+;!#3I+Q1Of6!vK4;!vKI!u<?>!u<37!u<=>f7Q1KQ1Lf3!#6L&jO1!sH0!uL<<!u'+<f7!uL/7Q1VQ1QQ1WQ!#5T%j!#5T$!ua1<!uaGQ1bf:f=f<!x~+>f=!x~8>!x~1!sW$=f?f>!x~;!vZ7@!vZ39!vZ=@f9!vZ&5!vZ'k!vZ1@!vZ<>!u|+>!|Y,Q1Of9!vZ4k!vZ7>!vZA!uP6A!uP3:!uP=Af:!uP&6f2!uP%l!uP1A!uP<?!tr+?!}Y%!uP':!uP4l!uP7?!uP?Q1bf>fAf@!x|+BfA!x|8B!x|1!sW$=fCfBO!#8`<!vI'C!vI3<!vI=Cf<!vI&8f4!vI%m!vI1C!vI<A!uk+A!|[,Q1Of<!vI4m!vI7A!vI9!u?,D!u?3=!u?=Df=!u?&9f5f1O3S1n!u?1DQ1Of1!#<w%o!uI9B!tk+Bf=!uI/=!uI4n!uI7BQ1o!s]/1Q!#@p1Q1_f1O2Q1`f1!#@f'!ut1bfBfEfD!y9+FfE!y98F!y91!sW$=fGfF!y9;!vr$F!vr3?!vr=Gf@!vr&<f8f4O3S1p!vr1G!#;y%!vr$q!vr9E!v<+Ef@!v;/@!vr4p!vr7EQ1q!s]/4!vr74!vr%4!vr:!t~'HfA!uH&=f9f5O3S1r!uH1HQ1Of5!uH&s!uH9F!tj+F!{k,Q1OfA!uH4r!uH7FQ1s!s]/5!uH75!uH%5!uH6Q1bfFfIfH!y:+JfI!y:8JO!y:0!sW$=fKfJ!y:;!uz$JfC!vD&?f;f7O3!vA1KQ1Of8!vA&t!vA9I!uc+IfD!ub/D!vA4Lf@f<f8O3!vI7IQ1t!se/8!vI78!vI%8!vI8!u+'L!#:=%!u+$u!u+9J!tF+J!zu,Q1OfE!u+6Af=f9!u+9JQ1u!se/9!u+79!u+%9!u+4Q1bfJfMfL!xM+NfM!xM8NO!xM0!sW$=fOfN!xM@NQ1Of;!v$$!u}9M!u?+MfH!u>/H!u}6Df@f<!u}9MQ!#8[$Q!wP+!#8m&!v+5<!v+%<!v+8MfPfO!v++QfP!v+8Q!v+1OO3g00]YS1v!#?3&!#KAOV!#MJ4V!#MJ3V!#;d;U!u}+U!#MJ3U!#MJP!s-$3fLQ1v!u7OU!#892O!#890S1w!uA/UfO!uS2U!uS<T!uS+TfO!xJ/O!#J03T!ubOfH!uZ$!uG:T!uG3N!#:Z<TfN!#4r%J!#F\&x!#4u0T!uT<S!u3+S!|q%!uT'N!{f4x!{^7S!uiGfDQ!zW,!uX'S!uX3M!uX=SfM!uX&IfE!uX%y!uX1S!uX<!#Z,'fR!~L,Q1OfM!uX4y!uX7R!uX?f@g00^3S1z!uL&R!uL3L!zG3{!u,/RfL!uO&HfDf@O3S1|O1S1}O4S1~!sN-Q!#?'$QO2S20!u_$S21!ub4Q!u++QfL!ub/L!ub4|!ub7QQ!#KY$!s]'@!#4m6@O2Q1`f@!#4m3S2!s'$3O2g00^NQ1BfPfS!v1&{f<f2f1g00`>S24!#4|/!v~$!#4|'S25fP!sZ$Wg00b8S26Q1{O1O1!#Is%!y[%Tf0!z|%g!s2$!#\r+hf1!t^'7!sP&!}|$S28!sS&1!sS$S29!sV&!sT&:!sE%!#]\&Wg00c`S2;Q!s%7g00d?S2<O1O1S2=O1!s$,S2>O1S2?O2S2@!#5g$Tf2!tB$O2f0Q1Tf3fVO2S2A!t_&4!u4/5!t\%Bg00d^S2C!xK&!vM'PQ!#i%3!s%Vg00fKS2DQ!s%812Q!sA;!sS6!#dF$2E!uz/!v-1F!sA;!s$M!{L,!vG&!s5'!v0k!u\@!u7f!xD%Gg00g0S2H!z&&2@f7O2S2IQ!#gc$!zV$J!{='Q1h!sE%KQ2J!|e$g[S2LQ2IQ2JQ!s<$g00hCS2M!|$'TQ1;f0i251x!|]$5!s9%!#mK$hhS2N!{w%0O2O1i261y!sM$6!sS%S2OQ2@Q1hg00iFS2P!s}'!s%/O!t1$!t+'!s19O!tB+ilS2Q!s1%jF!s<+jiQ1O!tU&4O2i271m!sb$7i281n!s1$8S2!#3B$CQ!sh$!|3%2?!#l#$kMS2Sg00l2S2T!tl-W!s%$!td82T!so'Wf0O!#<x&5S2UQ2>Q1Q!sD'QO2O<S2VOBf7f7!s<%!wN%WO<Q2NQ2JO1O6g00lQS2X!#DO+PfLfHO3O2S2YO1S2Z!#61$Q1WQ2YO1O2S2[g00m6Q1ZQ1[O2S2\Q1`!sI$ZO2S2]!sW'[O2!s?'\!#F`&S2^!s/'_!sN'!s\$`g00m^S2ag00n:!t&%f1O3pB0000i292Ha!ua$9S2bQ2`Q2a!sf'\!#Ge,!sF$cf1Q2Qg00n^g00oD!t4'O2Q2]eO1S2dQ2^!w6-Hg00oeS2e!#C0$2eO1g010QS2f!xY$10oS2gQ1;f!{g$hf1Q!s5%!vE$iO4g011MS2jQ1;!sa$1kS2kg012OS2l!s;'3:S2mg013YS2nQ2ng0149S2og014YS2pQ!sQ&Q2mQ!sG$Q!sB$5=S2q!sB;aS2r!tq%6LS2sQ1;!#4}'2S2tg016oS2uQ!sA%1!t~$v!t~$7VS2wO7S2xQ!t,9Q!t$'86!s}$vg018Y!ys+3S2yQ!t$,!#sb%2O4Q!s}%zO7g019<S2{Q2nO1Q!uW9Q2zQ2xO7O8g019^!sI,oO2S2|g01:@f0f2!{$$?g01;2S2}O2g01;R!s8&lf0f!xK$}O3dg01<X!ta$_f1O3O4S2~i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!z-$=i2>4__x!|w%>i2?4__x3!s4$?!yZ-gQ1Tf2f0!#8%%R!#=X$!#5Z&o!to$1T!#{z$S30!zr0=!s+$>!s+$?f0f;f<Q1Cf6O4i2@7__arith!tj$@i2A6__sat4!s6$Ai2B!s6%3!s6$B!s<'C4cstr!s4$CO4i2D5ATOPR!s7$Di2E2H!#3X$Ei2F2_H!s2$F!#4{$n20010!s#$12!s/&!sR'G2hi!s2$Gi2H2lo!s2$H!uz'!#AF,T!#AF/g01=7!sL%!t2$4O1S31!#@:1Q26Q1w!#9^$!x>%9!vD0G!s+$HeO6O:Q1zQ1~Q23g01=WS32!#C0'fLQ1}f8f2Q24Q25fPfL!#Da&:Q1}O2!#Bb,!#B;$28Q!#An,fP!tY$;!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%b!#5e%Kg01?GS33Q1;Q19Q1Gg01?cS34!s7$?!#]N&fHQ1D!s9$P!#MH&2!#MN,35!#J>$!sK,!#KU%!#Mf%S36!sA&!s/+1PQ17!#VT%;O1O3!s$%S37!s9'n01!#9u$20000!s]'_!s/-!sa,S38O3O4O1O2O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$12!#[7'fP!#[6%2AQ2BQ!#Zg+2GQ!#UV'1OfT!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#Aj~!#AjbQ!#Ae,Q!#A`3LQ!#@Q;!#@3+S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO2S8Pf7O2S8QQ1Tf6fTO2S8R!#mo+Of!#j_$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%aWQ39O1S8SQ1P!$$k&8T!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/e!s3/f!s3/g!s3/h!s3/i!s3/j!s3/k!s3/l!s3/m!s3/n!s3/o!s3/p!s3/q!s3/r!s3/s!s3/t!s3/u!s3/v!s3/w!s3/x!s3/y!s3/z!s3/{!s3/|!s3/}!s3/~!s3-90!s3/1!s3/2!s3/3!s3/4!s3/5!s3/6!s3/7!s3/8!s3/9!s3/:!s3/;!s3/<!s3/=!s3/>!s3/?!s3/@!s3/A!s3/B!s3/C!s3/D!s3/E!s3/F!s3/G!s3/H!s3/I!s3/J!s3/K!s3/L!s3/M!s3/N!s3/O!s3/P!s3/Q!s3/R!s3/!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/9!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/:!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/;!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/<!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=!~a/=hO2S=if7O2S=jQ8RO2Q2LQ8QQ8RQ!s7$Q!$p32!$m7&TQ2OQ8PQ=iQ!$oW^2RfTf!$mx%fTO2Q8OQ=hQ2SQ!$n^KUQ8N!sZ,!s]+2!s],Q!%[Z'!um$!s_%S=kg01@@S=lQ8MQ=g!sg<=kQ=lQ8LQ=f!sJCKQ=e!sJCJQ=d!sJCIQ=c!sJCHQ=b!sJCGQ=a!sJCFQ=`!sJCEQ=_!sJCDQ=^!sJCCQ=]!sJCBQ=\!sJCAQ=[!sJC@Q=Z!sJC?Q=Y!sJC>Q=X!sJC=Q=W!sJC<Q=V!sJC;Q=U!sJC:Q=T!sJC9Q=S!sJC8Q=R!sJC7Q=Q!sJC6Q=P!sJC5Q=O!sJC4Q=N!sJC3Q=M!sJC2Q=L!sJC1Q=K!sJC0Q=J!sJB7~Q=I!sJC}Q=H!sJC|Q=G!sJC{Q=F!sJCzQ=E!sJCyQ=D!sJCxQ=C!sJCwQ=B!sJCvQ=A!sJCuQ=@!sJCtQ=?!sJCsQ=>!sJCrQ==!sJCqQ=<!sJCpQ=;!sJCoQ=:!sJCnQ=9!sJCmQ=8!sJClQ=7!sJCkQ=6!sJCjQ=5!sJCiQ=4!sJChQ=3!sJCgQ=2!sJCfQ=1!sJCeQ=0!sJCdQ<~!sJCcQ<}!sJCbQ<|!sJCaQ<{!sJC`Q<z!sJC_Q<y!sJC^Q<x!sJC]Q<w!sJC\Q<v!sJC[Q<u!sJCZQ<t!sJCYQ<s!sJCXQ<r!sJCWQ<q!sJCVQ<p!sJCUQ<o!sJCTQ<n!sJCSQ<m!sJCRQ<l!sJCQQ<k!sJCPQ<j!sJCOQ<i!sJCNQ<h!sJCMQ<!#GBB7LQ<!#GBB7KQ<!#GBB7JQ<!#GBB7IQ<!#GBB7HQ<!#GBB7GQ<!#GBB7FQ<!#GBB7EQ<!#GBB7DQ<!#GBB7CQ<!#GBB7BQ<!#GBB7AQ<!#GBB7@Q<!#GBB7?Q<!#GBB7>Q<!#GBB7=Q<!#GBB7<Q<!#GBB7;Q<!#GBB7:Q<!#GBB79Q<!#GBB78Q<!#GBB77Q<!#GBB76Q<!#GBB75Q<!#GBB74Q<!#GBB73Q<!#GBB72Q<!#GBB71Q<!#GBB70Q<!#GBB6~Q<!#GBB6}Q<!#GBB6|Q<!#GBB6{Q<!#GBB6zQ<!#GBB6yQ<!#GBB6xQ<!#GBB6wQ<!#GBB6vQ<!#GBB6uQ<!#GBB6tQ<!#GBB6sQ<!#GBB6rQ<!#GBB6qQ<!#GBB6pQ<!#GBB6oQ<!#GBB6nQ<!#GBB6mQ<!#GBB6lQ<!#GBB6kQ<!#GBB6jQ<!#GBB6iQ<!#GBB6hQ<!#GBB6gQ<!#GBB6fQ<!#GBB6eQ<!#GBB6dQ;!#GBB6cQ;!#GBB6bQ;!#GBB6aQ;!#GBB6`Q;!#GBB6_Q;!#GBB6^Q;!#GBB6]Q;!#GBB6\Q;!#GBB6[Q;!#GBB6ZQ;!#GBB6YQ;!#GBB6XQ;!#GBB6WQ;!#GBB6VQ;!#GBB6UQ;!#GBB6TQ;!#GBB6SQ;!#GBB6RQ;!#GBB6QQ;!#GBB6PQ;!#GBB6OQ;!#GBB6NQ;!#GBB6MQ;!#GBB6LQ;!#GBB6KQ;!#GBB6JQ;!#GBB6IQ;!#GBB6HQ;!#GBB6GQ;!#GBB6FQ;!#GBB6EQ;!#GBB6DQ;!#GBB6CQ;!#GBB6BQ;!#GBB6AQ;!#GBB6@Q;!#GBB6?Q;!#GBB6>Q;!#GBB6=Q;!#GBB6<Q;!#GBB6;Q;!#GBB6:Q;!#GBB69Q;!#GBB68Q;!#GBB67Q;!#GBB66Q;!#GBB65Q;!#GBB64Q;!#GBB63Q;!#GBB62Q;!#GBB61Q;!#GBB60Q;!#GBB5~Q;!#GBB5}Q;!#GBB5|Q;!#GBB5{Q;!#GBB5zQ;!#GBB5yQ;!#GBB5xQ;!#GBB5wQ;!#GBB5vQ;!#GBB5uQ;!#GBB5tQ;!#GBB5sQ;!#GBB5rQ;!#GBB5qQ;!#GBB5pQ;!#GBB5oQ;!#GBB5nQ;!#GBB5mQ;!#GBB5lQ;!#GBB5kQ;!#GBB5jQ;!#GBB5iQ;!#GBB5hQ;!#GBB5gQ;!#GBB5fQ;!#GBB5eQ;!#GBB5dQ:!#GBB5cQ:!#GBB5bQ:!#GBB5aQ:!#GBB5`Q:!#GBB5_Q:!#GBB5^Q:!#GBB5]Q:!#GBB5\Q:!#GBB5[Q:!#GBB5ZQ:!#GBB5YQ:!#GBB5XQ:!#GBB5WQ:!#GBB5VQ:!#GBB5UQ:!#GBB5TQ:!#GBB5SQ:!#GBB5RQ:!#GBB5QQ:!#GBB5PQ:!#GBB5OQ:!#GBB5NQ:!#GBB5MQ:!#GBB5LQ:!#GBB5KQ:!#GBB5JQ:!#GBB5IQ:!#GBB5HQ:!#GBB5GQ:!#GBB5FQ:!#GBB5EQ:!#GBB5DQ:!#GBB5CQ:!#GBB5BQ:!#GBB5AQ:!#GBB5@Q:!#GBB5?Q:!#GBB5>Q:!#GBB5=Q:!#GBB5<Q:!#GBB5;Q:!#GBB5:Q:!#GBB59Q:!#GBB58Q:!#GBB57Q:!#GBB56Q:!#GBB55Q:!#GBB54Q:!#GBB53Q:!#GBB52Q:!#GBB51Q:!#GBB50Q:!#GBB4~Q:!#GBB4}Q:!#GBB4|Q:!#GBB4{Q:!#GBB4zQ:!#GBB4yQ:!#GBB4xQ:!#GBB4wQ:!#GBB4vQ:!#GBB4uQ:!#GBB4tQ:!#GBB4sQ:!#GBB4rQ:!#GBB4qQ:!#GBB4pQ:!#GBB4oQ:!#GBB4nQ:!#GBB4mQ:!#GBB4lQ:!#GBB4kQ:!#GBB4jQ:!#GBB4iQ:!#GBB4hQ:!#GBB4gQ:!#GBB4fQ:!#GBB4eQ:!#GBB4dQ9!#GBB4cQ9!#GBB4bQ9!#GBB4aQ9!#GBB4`Q9!#GBB4_Q9!#GBB4^Q9!#GBB4]Q9!#GBB4\Q9!#GBB4[Q9!#GBB4ZQ9!#GBB4YQ9!#GBB4XQ9!#GBB4WQ9!#GBB4VQ9!#GBB4UQ9!#GBB4TQ9!#GBB4SQ9!#GBB4RQ9!#GBB4QQ9!#GBB4PQ9!#GBB4OQ9!#GBB4NQ9!#GBB4MQ9!#GBB4LQ9!#GBB4KQ9!#GBB4JQ9!#GBB4IQ9!#GBB4HQ9!#GBB4GQ9!#GBB4FQ9!#GBB4EQ9!#GBB4DQ9!#GBB4CQ9!#GBB4BQ9!#GBB4AQ9!#GBB4@Q9!#GBB4?Q9!#GBB4>Q9!#GBB4=Q9!#GBB4<Q9!#GBB4;Q9!#GBB4:Q9!#GBB49Q9!#GBB48Q9!#GBB47Q9!#GBB46Q9!#GBB45Q9!#GBB44Q9!#GBB43Q9!#GBB42Q9!#GBB41Q9!#GBB40Q9!#GBB3~Q9!#GBB3}Q9!#GBB3|Q9!#GBB3{Q9!#GBB3zQ9!#GBB3yQ9!#GBB3xQ9!#GBB3wQ9!#GBB3vQ9!#GBB3uQ9!#GBB3tQ9!#GBB3sQ9!#GBB3rQ9!#GBB3qQ9!#GBB3pQ9!#GBB3oQ9!#GBB3nQ9!#GBB3mQ9!#GBB3lQ9!#GBB3kQ9!#GBB3jQ9!#GBB3iQ9!#GBB3hQ9!#GBB3gQ9!#GBB3fQ9!#GBB3eQ9!#GBB3dQ8!#GBB3cQ8!#GBB3bQ8!#GBB3aQ8!#GBB3`Q8!#GBB3_Q8!#GBB3^Q8!#GBB3]Q8!#GBB3\Q8!#GBB3[Q8!#GBB3ZQ8!#GBB3YQ8!#GBB3XQ8!#GBB3WQ8!#GBB3VQ8!#GBB3UQ8!#GBB3TQ8!#GBB3SQ8!#GBB3RQ8!#GBB3QQ8!#GBB3PQ8!#GBB3OQ8!#GBB3NQ8!#GBB3MQ8!#GBB3LQ8!#GBB3KQ8!#GBB3JQ8!#GBB3IQ8!#GBB3HQ8!#GBB3GQ8!#GBB3FQ8!#GBB3EQ8!#GBB3DQ8!#GBB3CQ8!#GBB3BQ8!#GBB3AQ8!#GBB3@Q8!#GBB3?Q8!#GBB3>Q8!#GBB3=Q8!#GBB3<Q8!#GBB3;Q8!#GBB3:Q8!#GBB39Q8S!&hs%8SO2O<!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$1!&r@%!&r6%8RO1O6Q2XQ39O1!&p2%8SO2Q!&rD-QfMfIO3O2S=m!sL+1WQ=mO1O2Q2\Q2_Q2bQ2cQ2dQ2^p-0!s%%!~4&1;Q1DQ2eg01@dg01APS=n!&mE$B9S=o!~X$=O2Q!s<$Q!s7&;Q2<!t-$!s6&<O2O3O3g01BbO2Q1HQ2eO1O3S=p!&q>&Q2f!sQ$!s+%hf3Q2iO4f1g01CNS=q!&UY$4Q!&q2%Q2k!&m|8!&oI=!&o%&4O2S=r!&o:+35O2S=s!&o8%Q!&o-'k!&qC9ClS=t!sB:DPS=u!sB7f5O6S=vQ!s`9!u-A=s!t{$v!tp'!t0:6O6S=wO7!u:/!&qB8!sg:7O6S=!&s,@Q!vW&!tZ'O7O8O8Q2|Q2~!&q+$!&px$!&po$!&pg$!&p_$!&pW$i2I4__p!&q%$Ii2J4__p!%2y$Ji2K4__p!&q%$K!zH7Tf1f2O2S=yQ1@f4Q1@Q30!',[$Q1gf7!&q/$!'4b%!'A_/!&q21!s+$I!s+$J!s+$Kf0!&',%ZQ1O!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%cW!&RAIR!&RAFO!%NV,!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0C!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0~!s0:O2!+6S0Z!+#u5VfRfN!+#u8_!'wi%!+#u1N!'r-6NO2Q1`fN!'r-/!sB$!'s^'_O2f_f<fZf8fAO8!'YD$!'X|$!'Y00L5cstr0!s5$L!'Y7&!'Y-$pB012F!s+$E!'Xz11!'Xz2!s+$G!s+$!'Xn&!'X@,f!#ZM01LfKfGfCO!vW%!'XO&1Tf1fO!#im/!'XU/9Q1zQ21Q22Q!'XP,Q20Q1Sf4!'XQ+!s8$!t=+SO2O1S=z!'XU?Q!+1s$QO2S={Q2?!'>S,Q={!'>TGQ!+,Y$!si$|!si$S=}!%{c$~!'mA$=|O2S>0O!&ot+Q=|!sX%>1!sP$>2Q!sF$2LQ=~Q>0Q!s7$!%|5@=}Q>1!%|5aQ=|Q=|!$$v%=|!'kz&Q!'jo+!#wU%>0!#wU$ZQ2[!#vu=!#oY2!#uw3!#u`%f!#v/'if2!s;'O4!#uwbt!#ul+!'Nz$!}X$1O2S>3!#uvH!#u7:!#uQ<=w!s@<x!#v,W>3!u<$y!#v,A8O6O7!s$%!#v-Y9O6!vnHy!#v'Y!#u{$!#us$!#uk$i2M4__p4!s4$Mi2N4__p5!s4$N!yZ=!#v+'f5Q1@f6!#67%3Q1oO2f7!#5^+gf9!s?&Of2!#6P%!#vIT!s+$M!s+$N!#vU&Q!+,[$QO!s}%!+J70M!#7Q6M!#7Q$M!#7Q'!sS&Y!#8l5UfQfM!#8l3Tf^fY!#8,2^O2f^f;fMf7f@O:!#8,:!#7v0!#4Y/G!#4#%4!#5D$6!t9%5Q>4O2O2e!wS$!#8J80!#8JPQ1Of!+aX%>5Q=z!#8;,Q>5!#8<=f3O4!s$/i2O2FW!t5$Oi2P2WM!s2$Pi2Q2MU!s2$Qi2R1!'lL$Ri2S2A!#}&$S!u8+1!#:\8i2T2A!#}d$T!sREU1C!s1$U!sQC!s+$0!sL7125!sL11!sLH2!sLH3!sLCi2V1!vg%Vi2W1B!s1$Wi2X2m'!s2$X!s+$7o").
Qed.

(* [comment removed for export] *)
Lemma rraw_free_bridge : forall st s (p : bptr) (pf : aptr) (o : mem) Q1 Q ms,
  strip st = ps_m s -> s_atop (ps_m s) = ATOP ->
  hdr_ok pans_mem pupd_mem st pf (fst p) ->
  rimplT o (free st (Some pf)) s Q1 ms ->
  (forall st' s' ms', Q1 st' s' ms' -> Q tt (set_m (strip st') s') ms') ->
  implM (run_segments psegs rc_inp rc_sp rc_mb) (raw_free p) s Q ms.
Proof.
  intros st s p pf o Q1 Q ms Hst Hat Hh H HQ. unfold raw_free.
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun a s1 ms1 => a = s /\ s1 = s /\ ms1 = ms)).
  { apply implM_get. apply evt_done. repeat split; reflexivity. }
  intros s0 s1 ms1 (-> & -> & ->). cbv beta. rewrite Hat.
  eapply (implM_bind (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ (fun cs s' ms' => exists st', Q1 st' s' ms' /\ strip st' = cs)).
  { rewrite <- Hst. eapply (rimplT_strel FREL o (free st (Some pf)) (cfree (strip st) (Some (fst p))) s Q1).
    - unfold mrun. apply free_control. exact Hh.
    - exact H.
    - intros o1 st' cs s' ms' HR H1. exists st'. split; [exact H1|]. unfold FREL in HR. exact HR. }
  intros cs s' ms' (st' & H1 & <-). cbv beta.
  apply implM_upd. apply evt_done. eapply HQ. exact H1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rpres_except (C : Z -> Prop) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> ~ C a ->
    m' (wa a) = m (wa a) /\ (wview (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) <> None -> wview (run_segments psegs rc_inp rc_sp rc_mb) m' (wa a) <> None).

Lemma rpres_except_refl C m : rpres_except C m m.
Proof. intros a _ _; auto. Qed.
Lemma rpres_except_trans C m1 m2 m3 : rpres_except C m1 m2 -> rpres_except C m2 m3 -> rpres_except C m1 m3.
Proof. intros H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 W1]. destruct (H2 a Ha Hc) as [E2 W2]. split; [congruence|auto]. Qed.
Lemma rpres_except_mono (C C' : Z -> Prop) m m' : rpres_except C m m' -> (forall a, C a -> C' a) -> rpres_except C' m m'.
Proof. intros H HC a Ha Hc. apply H; [exact Ha|]. intros Hc'. apply Hc, HC, Hc'. Qed.

(* [comment removed for export] *)
Lemma rpres_except_of_munch C W m m' :
  munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> (forall a, 0 <= a < 2^64 -> ~ C a -> outside W a) -> rpres_except C m m'.
Proof.
  intros MU WM HW a Ha Hc. split.
  - apply MU. rewrite wa_unsigned by lia. apply HW; assumption.
  - apply WM.
Qed.

Lemma rpres_except_bytes_at C m m' A bs :
  rpres_except C m m' -> bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> ~ C a) ->
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m' A bs.
Proof.
  intros HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(apply HR; lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma rpres_except_wr_at C m m' A n :
  rpres_except C m m' -> wr_at (run_segments psegs rc_inp rc_sp rc_mb) m A n -> (forall a, A <= a < A + n -> ~ C a) -> wr_at (run_segments psegs rc_inp rc_sp rc_mb) m' A n.
Proof.
  intros HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(apply HR; lia)) as [_ W]. apply W, HW, Hi.
Qed.

Lemma rpres_except_rw_cells C m m' A cs :
  rpres_except C m m' -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ C a) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs.
Proof.
  intros HP [[Hwf HB] HW] HR. split; [split; [exact Hwf|]|].
  - eapply rpres_except_bytes_at; eauto. rewrite cells_bytes_length by assumption. exact HR.
  - eapply rpres_except_wr_at; eauto.
Qed.

Lemma rpres_except_stk C m m' lo hi :
  rpres_except C m m' -> stk (run_segments psegs rc_inp rc_sp rc_mb) m lo hi -> (forall a, lo <= a < hi -> ~ C a) -> stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo hi.
Proof.
  intros HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(apply HR; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

(* [comment removed for export] *)
Definition ralloc_fp (K : rkind -> Prop) (st1 : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ errno_addr (Z_to_bv 64 0x73030) <= a < errno_addr (Z_to_bv 64 0x73030) + 4
  \/ RCTX <= a < RCTX + 928
  \/ exists rid r, (s_regions st1) !! rid = Some r /\ K (r_kind r) /\ lr_lo r <= a < r_base r + round_up_pg (r_len r).
  (* [comment removed for export] *)

Definition RAM_STACK : Z := 144.   (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma rfresh_image st a : fresh_addr st a -> s_reserved st = ref_reserved -> a < 0x10000 \/ 0x94000 <= a.
Proof.
  intros [_ FR] RS. unfold live_ranges in FR. rewrite RS in FR.
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; right; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; right; right; left; reflexivity)). lia.
Qed.

Definition ram_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : mstate) (s : PState) (lo : Z) (m : mem)
    (st1 : mstate) (mo : optr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (pw st1 mo) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp)
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' (bv_unsigned sp)
    /\ rpres_except (fun a => ralloc_fp (fun k => k <> RKGroup) st1 lo (bv_unsigned sp) a \/ fresh_addr st a) m m'
    /\ rmrep st1 m' /\ ticks_ok st1
    /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ am_rel st st1 mo.

(* [comment removed for export] *)
Definition ralloc_meta_stmt (am_pre : mstate -> Prop) : Prop :=
  forall (R : Type) (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : mstate) (lo : Z) (errv : word),
  am_pre st -> rmrep st m -> ticks_ok st -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RAM_STACK ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (errno_addr tp) [C4 errv] -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  tp = Z_to_bv 64 0x73030 ->
  (forall st1 mo s' ms',
     ram_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m st1 mo s' ms' ->
     brk_link_ps st1 s' ->
     rimplT o (k st1 mo) s' Q ms') ->
  rimplT o (alloc_meta st k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
End CANSEC2.
