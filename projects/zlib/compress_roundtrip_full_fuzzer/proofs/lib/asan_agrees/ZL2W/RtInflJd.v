(* ASan 1.4 (        carries it,           s1): the statement is RtU2Twin0S 1.4's inflate_JdMstmtRWE: its room line
   is `in_chunk base Q aout` (          s1 (B); 1.4's uncompress2_z has no 1-byte buffer, so 1.3.1's frame arm is
   dead) and its window chain is RT_iface.updw_chw.  The proof is unchanged: it passes both premises whole to the 1.4
   tops (W5AD/AI Zg_inflate_top_rgA / rgAS, g-residue's), which state the same two lines.  It builds once they do. *)
(** * ZL2W.RtInflJd — inflate(strm, fl) on the ASan round-trip image at J, at zlib's DEFAULT allocator (zcalloc), in
      REGION form, against the model act [if wants then zcalloc_sA (window size) else ret None] of rzc_specA
      uncompress2's window (            ,           ;           s2a,        's shape 2 of note-0021 at the region form,
      my refinement (c)).  NEW.
    The donor is my W5AD/AI clone (                     pc-inflate's e3 inflate family at the V class with zlib's own
    allocator words, so the window's malloc is reached through zcalloc's tail call, trace head ZA_UPDW_RA):
    - the arm that does not allocate (wants = false): the clone's top inflate_proofG_rg (W5AD/AI/Zg_inflate_top_rgA,
      statement W5AD/AI/Zg_infl_iface_flD.inflate_cpsG_rgD) by RtDinitJ.JM_cps, the act's return None;
    - the arm that allocates (wants = true): the top's SPLIT at the window malloc (W5AD/AI/Zg_inflate_top_rgAS
      .inflate_rgD_split, my port of g-residue's mk_topS3 / mk_leaveS3 / mk_updwS3) to [zcall_atD] (W5AD/AI/Zg_zcallD:
      malloc's entry), the malloc by JM_bind on       's chain core [MALLCH], then JM_cps over the continuation; the
      act's return Some (bA Aw, Aw).
    The pre is inflate_cpsG_rgD's without the CPS class; the post is its post at J, with the act's result tied to the
    window: [if wants then exists pw, r = Some pw /\ w' = Some (gaddr pw) else r = None /\ w' = w].
    r2 (      , over the clone re-cut with HDR1's header arms and the closed instance, mirroring pc-inflate's twin run
    wt13dry): [inflate_JdC_c14] closes the clone's CPS premises from the RT instance's two V records (RCV / RCI) and
    the V malloc contract (MALLOCV): AF, SM0, MCPY by the records, ADLER32 by W5A/A/Zg_adler32A.adler32_gA, LOOPF by the
    clone's Zg_zlib_infl_closed_flA.loopL_closed_all (the 12 header arms by HDR1's hdr_okA, re-cut).
    r3 (      , the n = 0 fourth twin;           s2,        s2): over the clone re-cut on the chunk-or-frame kit (      ),
    the room may be a slot of a caller's frame (       's RW frame arm: acc / wr_at at m, apart from the stream,
    aout < 258), and the live list is an equation, pre and post (F1 cure (a)): the statement is RtU2Twin0S's
    inflate_JdMstmtRWE.  The proof passes the premises to the clone's top and its split (       's frame-room case).
    r4 (      ): the frame arm also carries a non-NULL input `0 < P` (       's        cure (a), as in flD         
    l.85 and the coming         ); the charge is e3 AMEND-5's (ZA_INFLATE_COSTQ / i_pot, by name).
    r5 (      ,           s2 / s4): the charge is e3 AMEND-6's (                                ), the window term alone, in the pre's need and in the post; the e3 Require goes (no e3 name is used).
    r6 (            ,                  ;           s1): over the kit at zero (n6/v10) and        's AMEND-6 top and split: SM0 is RT_ifaceVF.stack_malloc_contractVF RT 0, as the top and the split take it; inflate_JdC_c14 takes SMVF0 / SMVF2 (              's            proves both at the runtime) in place of RCI, as the closed instance's loopL_closed_all now does. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Input Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
(* [        ASan 1.4,           s3] the wide malloc core (              's         ) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJchw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtDinitJ.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
(* [        ASan 1.4] the wild malloc contract (              's RT_ifaceVIw         ) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVIw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_loopLA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_adler32A.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zlib_infl_closed_flA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_iface_flD.
(* r5: no e3 Require (AMEND-6 names no e3 definition) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgAS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallD.
(* [        ASan 1.4] the split's wide malloc entry (       's Zg_zcallDw         ) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallDw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallDwT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJzcallT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
#[local] Transparent the_zapi.
(* kitfix4 alias stage: Module TOP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgA expanded *)
(* kitfix4 alias stage: Module TOPS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgAS expanded *)
(* kitfix4 alias stage: Module FLD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_iface_flD expanded *)

Section INFLJD.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MR_clV : forall mo0, vmgrow_stable (fun mo => forall mm, MR mm mo0 -> MR mm mo).
(** the malloc core at J under an ASan chain (      's W5D/MallocCoreJch) *)
Hypothesis MALLCHW : malloc_coreJchw step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
(** the clone's CPS premises: the RT instance's V contracts (stack_malloc 0, the window malloc at CPS for the arms that
    do not allocate, memcpy), adler32, and the clone's loop at every flush *)
Hypothesis SM0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.stack_malloc_contractVF RT 0.
Hypothesis MALLOCV : malloc_contractV_gen_w RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADLER32 : adler32_specA.
Hypothesis LOOPF : forall fl, 0 <= fl <= 6 -> loopL_okA RT fl.

Let UPDW : updatewindow_cpsG RT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_updwA3.updatewindow_proofG RT AF MALLOCV MCPY.

(** the split's state AT malloc's entry, as a machine-state predicate (zcall_atD's body, the state pinned) *)
Definition zat_stD (n : Z) (Qc : (Model -> Prop) -> Z -> config -> Prop) (Σ : rts RT) (ms1 : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ms1 = entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m
    /\ 1 <= n <= 2 ^ 30 /\ a0 = Z_to_bv 64 n /\ tp = Z_to_bv 64 TP_A
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ unwind_chw m (stack_top_of (rt_sp0 RT Σ)) ra s0 sp
    /\ (forall (PMc' : Model -> Prop) (p : Z), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_atD RT Σ PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Qc PMc' p)).

(** the window malloc at J: a prefix that reaches [zcall_atD] for every V-class PMc, then malloc by the chain core,
    then the continuation to [POSTF p]; the act is zcalloc_sA n, its result the block at malloc's answer *)
Theorem JM_zcallD : forall (n : Z) (st : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (Σ : rts RT) (ms : machine_state)
    (Qc : (Model -> Prop) -> Z -> config -> Prop) (POSTF : Z -> rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc -> cps asegs (ASTA RT Σ PMc (eq ms)) (zcall_atD_w RT PMc n Qc)) ->
  (forall PMc p c, Qc PMc p c -> exists Σ', ASTA RT Σ' PMc (POSTF p Σ') c) ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA n) st
    (fun r st' Σ' ms' => exists p : Z, r = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st /\ POSTF p Σ' ms')
    Σ ms.
Proof.
  intros n st Σ ms Qc POSTF SPL QPOST.
  apply (RtDinitJ.JM_cps step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_clV MR_mat _ _ _ Σ ms (zat_stD n Qc) (fun _ => True)).
  - intros PMc FD MS. eapply cps_conseq; [exact (SPL PMc FD MS)| intros c H; exact H|].
    intros c (Σc & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
    exists Σc. split; [| exact I].
    eapply ASTA_conseq; [exact HA|]. intros ms1 <-.
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
      t5, t6, F, fc, m, lo.
    split; [reflexivity|]. do 9 (split; [assumption|]). exact HK.
  - intros Σc ms1 HP _.
    destruct HP as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA.
    eapply (JM_bind step nexit silent MR RT).
    { exact (MALLCHW Σc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
               H1 H2 H3 H4 H5 H6 H7 H8 H9). }
    intros p st2 Σ2 ms2 (m2 & RS & AFT & PRES & WR & ACC & LV & FR & SP & VS & CR & P0 & P16 & PT & SO).
    apply (RtDinitJ.JM_cps step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_clV MR_mat _ _ _ Σ2 ms2 (POSTF p) (fun _ => True)).
    + intros PMc FD MS. eapply cps_conseq; [exact (HK PMc p FD MS)| |].
      * intros c Hc. exists Σ2.
        split; [eapply ASTA_conseq; [exact Hc|]; intros ms0 <-; exists m2; split; [exact RS|]; split; [exact AFT|];
                split; [exact PRES|]; split; [exact WR| exact ACC]|].
        split; [exact LV|]. split; [exact FR|]. split; [exact SP|]. split; [exact VS|]. split; [exact CR|].
        split; [exact P0|]. split; [exact P16| exact PT].
      * intros c Hc. destruct (QPOST PMc p c Hc) as (Σ' & H). exists Σ'. split; [exact H| exact I].
    + intros Σ' ms' HP _. apply JM_ret. exists p. split; [reflexivity|]. split; [exact SO| exact HP].
Qed.

(** the post: inflate_cpsG_rgD's at J, with the act's result tied to the window, and the stdout state kept *)
Definition inflJd_post (R : zrepsA) (fl : Z) (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za) (aout : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
  : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => exists (w' : option Z) (p1' p2' : list byte) (ni' : Z),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s
    /\ (if i_wantsPA_fl fl inp is aout w then exists pw, r = Some pw /\ w' = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) else r = None /\ w' = w)
    /\ let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms'
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN w' As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp is aout w then mcost (i_wszPA fl inp is aout) else 0) <= rt_credit RT Σ'.

(** inflate_cpsG_rgD's pre at J (W5AD/AI/Zg_infl_iface_flD), without the CPS class *)
Definition inflate_JdStmt (R : zrepsA) : Prop :=
  forall (fl : Z) (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  0 <= fl <= 6 ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  Zlib_iface.zr_iA R m S (i_chunksN w As (i_wszA is)) is -> rt_live RT Σ = i_chunksN w As (i_wszA is) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (* [        ASan 1.4] inflate's window chain, named (RT_iface.updw_chw), as in RtU2Twin0S 1.4 / RtU2TwinsS 1.4 *)
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q ->
  (* [        ASan 1.4,           s1 (B)] the output room lies in a live chunk, at destLen 0 too (the harness's dest
     is a live allocation); 1.3.1's frame arm is dead at 1.4 (no 1-byte buffer) *)
  in_chunk base Q aout ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
    (if i_wantsPA_fl fl inp is aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (i_wszPA fl inp is aout) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None) s
    (inflJd_post R fl Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q As w base inp old is aout s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).

Theorem inflate_JdA : forall R : zrepsA, Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_zriA.zr_iA ->
  inflate_JdStmt R.
Proof.
  intros R RD. unfold inflate_JdStmt.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w base
    inp old is aout p1 p2 lo st.
  intros RFL H0 H1 H2 PUB ZR LVE SOK ENV UW CBYT CRNG INCP UBYT LUC U0 INU SEPCU T1 T2 T3 T4 LVM CRED.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgA.inflate_proofG_rgT RT AF SM0 MCPY ADLER32 LOOPF R RD) as HTOP.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgAS.inflate_rgD_splitT RT AF SM0 UPDW ADLER32 MCPY LOOPF R RD) as HSPL.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgA.inflate_cpsG_rgDT in HTOP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_inflate_top_rgAS.inflate_rgD_splitST in HSPL.
  specialize (HTOP fl Σ). specialize (HSPL fl Σ).
  destruct (i_wantsPA_fl fl inp is aout w) eqn:EWA.
  - (* the arm that allocates the window: the split, then the chain malloc core, then the continuation *)
    eapply JM_mono.
    { eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJzcallT.JM_zcallDT CE__ AR__ step nexit silent MR RT MR_mat MR_P MALLCHW
               (i_wszPA fl inp is aout) st Σ _ _
               (fun p Σ' ms => exists (p1' p2' : list byte) (ni' : Z),
                  let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
                  (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
                     /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
                     /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                          ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
                     /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (Q + zlength bs) ao' (i_total_out za is') p1' p2')
                     /\ ni' = P + (zlength inp - ai')
                     /\ Zlib_iface.zr_iA R m' S (i_chunksN (Some p) As (i_wszA is')) is'
                     /\ bytes_at asegs m' Q (to_bytes (zstore old 0 bs)))
                  /\ rt_live RT Σ' = i_chunksN (Some p) As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ
                  /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                  /\ rt_credit RT Σ - mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ')).
      - intros PMc FD MS.
        exact (HSPL PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w
                 base inp old is aout p1 p2 lo RFL FD MS H0 H1 H2 PUB ZR LVE SOK ENV UW CBYT CRNG INCP UBYT LUC U0 INU SEPCU
                 T1 T2 T3 T4 LVM CRED EWA).
      - intros Σ2 PMc p c Hc. cbv beta zeta in Hc. destruct Hc as (Σ' & p1' & p2' & ni' & TR & Hc).
        exists Σ'. split; [| exact TR]. revert Hc. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
        intros (HA & HW & HL & HF & HS & HV & HC).
        eapply ASTA_conseq; [exact HA|]. intros ms Hms. exists p1', p2', ni'.
        split; [exact Hms|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV|].
        rewrite EWA in HC. exact HC. }
    intros r s' Σ' ms' (p & -> & SO & p1' & p2' & ni' & HP).
    unfold inflJd_post. exists (Some p), p1', p2', ni'. split; [exact SO|]. rewrite EWA.
    split; [exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p); split; reflexivity|].
    revert HP. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
    intros (HM & HL & HF & HS & HV & HC). split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|].
    split; [exact HV| exact HC].
  - (* the arm that does not allocate: the top whole, the act's return None *)
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.JM_cpsP step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_P MR_mat _ _ _ Σ _
             (fun Σ' ms => exists (w' : option Z) (p1' p2' : list byte) (ni' : Z),
                  let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
                  (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
                     /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
                     /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                          ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
                     /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (Q + zlength bs) ao' (i_total_out za is') p1' p2')
                     /\ ni' = P + (zlength inp - ai')
                     /\ Zlib_iface.zr_iA R m' S (i_chunksN w' As (i_wszA is')) is'
                     /\ bytes_at asegs m' Q (to_bytes (zstore old 0 bs)))
                  /\ w' = w
                  /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ
                  /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                  /\ rt_credit RT Σ - 0 <= rt_credit RT Σ')
             (fun Σ' => forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo)).
    + intros PMc FD MS. eapply cps_conseq.
      { (*         r2:          's closed_flA widens the output region (a live chunk, or a frame slot); ours is a chunk *)
        exact (HTOP PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w
                 base inp old is aout p1 p2 lo RFL FD MS H0 H1 H2 PUB ZR LVE SOK ENV UW CBYT CRNG INCP UBYT LUC U0 (or_introl INU) SEPCU
                 T1 T2 T3 T4 LVM CRED EWA). }
      { intros c Hc. exact Hc. }
      intros c (Σ' & w' & p1' & p2' & ni' & TR & Hc). exists Σ'. split; [| exact TR].
      revert Hc. rewrite EWA. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
      intros (HA & HW & HL & HF & HS & HV & HC).
      eapply ASTA_conseq; [exact HA|]. intros ms Hms. exists w', p1', p2', ni'.
      split; [exact Hms|]. split; [exact HW|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|].
      split; [exact HV| exact HC].
    + intros Σ' ms' _ TR. exact TR.
    + intros Σ' ms' HP _. apply JM_ret. destruct HP as (w' & p1' & p2' & ni' & HP).
      unfold inflJd_post. exists w', p1', p2', ni'. split; [reflexivity|]. rewrite EWA.
      revert HP. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
      intros (HM & HW & HL & HF & HS & HV & HC). split; [split; [reflexivity| exact HW]|].
      split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV| exact HC].
Qed.

(** the same at c14's rep (the one RtIinitJd / RtIendJd use): the clone's Z_zriA is c14's by conversion *)
Corollary inflate_JdA_c14 : forall R : zrepsA, Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.zr_iA ->
  inflate_JdStmt R.
Proof. intros R RD. apply inflate_JdA. rewrite RD. reflexivity. Qed.
End INFLJD.

(** ** r2: the clone's CPS premises closed from the RT instance's V records *)
Section INFLJDC.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis RCV : rt_contractsV RT.
Hypothesis SMVF0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.stack_malloc_contractVF RT 0.
Hypothesis SMVF2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.stack_malloc_contractVF RT 2.
Hypothesis MALLOCV : malloc_contractV_gen_w RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MALLCHW : malloc_coreJchw step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.

Theorem inflate_JdC_c14 : forall R : zrepsA, Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.zr_iA ->
  inflate_JdStmt step nexit silent MR RT R.
Proof using CE__ AR__ step nexit silent MR RT RCV SMVF0 SMVF2 MALLOCV MR_mat MR_P MALLCHW.
  exact (inflate_JdA_c14 step nexit silent MR RT (rcv_facts RT RCV) MR_mat MR_P MALLCHW SMVF0 MALLOCV
           (rcv_asan_memcpy RT RCV) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_adler32A.adler32_gA
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zlib_infl_closed_flA.loopL_closed_all RT RCV SMVF2)).
Qed.
End INFLJDC.
