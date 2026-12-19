(** * ZL2W.RtInflJG — inflate(strm, fl) on the ASan round-trip image at J, at the HARNESS allocator (rt_zalloc), in
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      REGION form: the MACHINE half of g-residue's item (b) text 3 (            ,           ;           s1, g-residue       
      "cut the generated RtInflJ").  NEW.
                's ZL2W/RtInflJd (        , the default allocator) re-pointed at the round-trip words:
    - the donor is pc-inflate's e3 twin         (live, twin-e3-r1) and its statement                           
      .inflate_cpsG_rgR (trace head        );
    - the arm that allocates is split by g-residue's e3 splits (W5AR/AI/Zg_inflate_top_rgAS.inflate_rgR_split ->
      Zg_infl_leaveA2S -> Zg_updwA3S -> Zg_zcallA r6 zcall_at, at rt_zalloc's entry), and the call is g-residue's
      ZL2W/RtZallocJch.rtzallocJch (the chain malloc core inside rt_zalloc), then rzc_specA's window pick (JM_pick);
    - [JM_zcallV] is g-residue's RtInflJ.JM_zcall at the V class (RtDinitJ.JM_cps at vmgrow_stable).
    The two arms are stated with the act's RESULT left to the caller (g-residue's text 2 / INFJ glue supplies rzc_specA's
    iask / ic_at): [inflate_JgA_ask] for `q <- zalloc_sA n ;; wj <- mpick n ;; ret (k q wj)` and [inflate_JgA_noask]
    for `ret b`.  The post is rgR's, at w' = Some p (the window malloc's answer) or w' = w, plus the stdout state.
    r2 (            ,                  ;           s2 / s4,                s4): the charge is e3 AMEND-6's (                                ), the window term alone: ZA_INFLATE_COSTG leaves the need (l.183) and the three posts (l.165, 220, 271).
    DEV r2u (unit-d,                  , over r2         , for              to adopt or refuse): at             's AMEND-6
    top (am6c, d58b8a81) and unit-d's rgAS (e3fd14c1) both tops take the F contract, so SM0 is
    stack_malloc_contractVF RT 0 (W5A/A/RT_ifaceVF,           ) in place of stack_malloc_contractV RT 0. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Input Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_infl_loopLA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_updwA3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA_e3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgAS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_zcallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_zcallAT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJzcallVT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA U_rt_zalloc UA_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtZallocJ RtZallocJch.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
#[local] Transparent the_zapi.
(* kitfix4 alias stage: Module TOP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgA expanded *)
(* kitfix4 alias stage: Module TOPS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgAS expanded *)
(* kitfix4 alias stage: Module FLR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA_e3 expanded *)

Section INFLJG.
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
(** the malloc core at J under an ASan chain (      's W5D/MallocCoreJch), as g-residue's RtZallocJch takes it *)
Hypothesis MALLCch : malloc_coreJch step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
(** e3's CPS premises: the RT instance's V contracts, adler32, e3's loop at every flush *)
Hypothesis SM0 : stack_malloc_contractVF RT 0.
Hypothesis MALLOCV : malloc_contractV_gen RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADLER32 : adler32_specA.
Hypothesis LOOPF : forall fl, 0 <= fl <= 6 -> loopL_okA RT fl.

Let UPDW : updatewindow_cpsG RT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_updwA3.updatewindow_proofG RT AF MALLOCV MCPY.

(** g-residue's RtInflJ.zat_st (the split's state AT rt_zalloc's entry, pinned), at the V class *)
Definition zat_stV (n : Z) (Qc : (Model -> Prop) -> Z -> config -> Prop) (Σ : rts RT) (ms1 : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ms1 = entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                   RtImageA.rta_zalloc_entry m
    /\ 1 <= n <= 0x8000000 /\ U_rt_zalloc.rt_zalloc_n a1 a2 = n /\ tp = Z_to_bv 64 0x5fa550
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ lo + RT_STACK + 16 <= bv_unsigned sp
    /\ (exists ras, In (UA_rt_alloc.rta_zalloc_ret1 :: ras) SITE_TRACES /\ ras <> []
                    /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras)
    /\ (forall (PMc' : Model -> Prop) (p : Z), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_at RT Σ PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Qc PMc' p)).

(** g-residue's RtInflJ.JM_zcall, at the V class: prefix to zcall_at, rt_zalloc by rtzallocJch, the window pick, then
    the continuation *)
Theorem JM_zcallV : forall {B : Type} (k : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> list Z -> B) (bs : list Z) (n : Z) (st : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (Σ : rts RT)
    (ms : machine_state) (Qc : (Model -> Prop) -> Z -> config -> Prop) (POSTF : Z -> rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc -> cps asegs (ASTA RT Σ PMc (eq ms)) (zcall_at RT PMc n Qc)) ->
  (forall PMc p c, Qc PMc p c -> exists Σ', ASTA RT Σ' PMc (POSTF p Σ') c) ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zalloc_sA n) (fun q => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState n) (fun wj => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (k q wj)))) st
    (fun r st' Σ' ms' => exists p : Z, r = k (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit n bs) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st /\ POSTF p Σ' ms')
    Σ ms.
Proof.
  intros B k bs n st Σ ms Qc POSTF SPL QPOST.
  apply (RtDinitJ.JM_cps step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_clV MR_mat _ _ _ Σ ms (zat_stV n Qc) (fun _ => True)).
  - intros PMc FD MS. eapply cps_conseq; [exact (SPL PMc FD MS)| intros c H; exact H|].
    intros c (Σc & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
      & H10 & HK).
    exists Σc. split; [| exact I].
    eapply ASTA_conseq; [exact HA|]. intros ms1 <-.
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
      t5, t6, F, fc, m, lo.
    split; [reflexivity|]. do 10 (split; [assumption|]). exact HK.
  - intros Σc ms1 HP _.
    destruct HP as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
      & H10 & HK).
    eapply (JM_bind step nexit silent MR RT).
    { exact (rtzallocJch step nexit silent MR RT AF MR_mat MALLCch Σc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n n lo
               ltac:(destruct (Z.eqb_spec n 0); lia) ltac:(lia) H2 H3 H4 H5 H6 H7 H8 H9 H10). }
    intros q st2 Σ2 ms2 (p & m2 & -> & RS & AFT & PRES & WR & ACC & LV & FR & SP & VS & CR & P0 & P16 & PT & SO).
    apply (JM_pick step nexit silent MR RT B n (fun wj => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (k (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p) wj)) st2 _ Σ2 ms2 bs).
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

(** rgR's post at the window [w'], plus the stdout state *)
Definition inflG_post (R : zrepsA) (fl : Z) (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za) (aout : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
    (w' : option Z) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState -> rts RT -> machine_state -> Prop :=
  fun s' Σ' ms' => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s /\ exists (p1' p2' : list byte) (ni' : Z),
    let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms'
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN w' As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs)
       /\ Permutation (rt_live RT Σ') (i_chunksN w' As (i_wszA is') ++ base) /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp is aout w then mcost (i_wszPA fl inp is aout) else 0)
          <= rt_credit RT Σ'.

(** inflate_cpsG_rgR's pre at J (e3's text without the CPS class), as a Prop over the call's words *)
Definition inflG_pre (R : zrepsA) (fl : Z) (Σ : rts RT) (ra sp gp tp s0 a0 a1 : word) (m : mem) (S P Q As : Z) (w : option Z)
    (base : list (Z * Z)) (inp old : list Z) (is : IS za) (aout : Z) (p1 p2 : list byte) (lo : Z) : Prop :=
  0 <= fl <= 6 /\
  a0 = wz S /\ a1 = wz fl /\ tp = wz TP_A /\
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) /\
  Zlib_iface.zr_iA R m S (i_chunksN w As (i_wszA is)) is /\ Permutation (rt_live RT Σ) (i_chunksN w As (i_wszA is) ++ base) /\
  strm_ok RT Σ m S /\ za_env RT Σ m sp lo /\
  (exists ras, In (0x85234 :: bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) /\
  bytes_at asegs m P (to_bytes inp) /\ Forall (fun c => 0 <= c < 256) inp /\
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) /\
  bytes_at asegs m Q (to_bytes old) /\ zlength old = aout /\ 0 < Q /\ in_chunk base Q aout /\
  (Q + aout <= P \/ P + zlength inp <= Q) /\
  0 <= i_total_in za is < 2^64 /\ zlength inp < 2^31 /\ 0 <= aout < 2^31 /\ 0 <= i_total_out za is < 2^64 /\
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX /\
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ.

(** the arm that allocates the window: zalloc_sA, the window pick, the caller's result *)
Theorem inflate_JgA_ask : forall {B : Type} (k : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> list Z -> B) (bs : list Z),
  forall R : zrepsA, Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA.zr_iA ->
  forall (fl : Z) (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  inflG_pre R fl Σ ra sp gp tp s0 a0 a1 m S P Q As w base inp old is aout p1 p2 lo ->
  i_wantsPA_fl fl inp is aout w = true ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zalloc_sA (i_wszPA fl inp is aout))
       (fun q => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState (i_wszPA fl inp is aout)) (fun wj => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (k q wj)))) s
    (fun r s' Σ' ms' => exists p : Z, r = k (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit (i_wszPA fl inp is aout) bs)
       /\ inflG_post R fl Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q As w base inp old is aout s (Some p) s' Σ' ms')
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).
Proof.
  intros B k bs R RD fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S P Q As w base inp old is aout p1 p2 lo st.
  intros (RFL & H0 & H1 & H2 & PUB & ZR & LVE & SOK & ENV & UW & CBYT & CRNG & INCP & UBYT & LUC & U0 & INU & SEPCU & T1 & T2 & T3
    & T4 & LVM & CRED) EWA.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgAS.inflate_rgR_splitT RT AF SM0 UPDW ADLER32 MCPY LOOPF R RD) as HSPL.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgAS.inflate_rgR_splitST in HSPL. specialize (HSPL fl Σ).
  eapply JM_mono.
  { eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJzcallVT.JM_zcallVT CE__ AR__ step nexit silent MR RT AF MR_mat MR_P MALLCch _
             k bs (i_wszPA fl inp is aout) st Σ _ _
             (fun p Σ' ms => exists (p1' p2' : list byte) (ni' : Z),
                let '(is', ai', ao', bs0, rc) := zi_inflatePA fl inp is aout true in
                (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
                   /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
                   /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                        ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
                   /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (Q + zlength bs0) ao' (i_total_out za is') p1' p2')
                   /\ ni' = P + (zlength inp - ai')
                   /\ Zlib_iface.zr_iA R m' S (i_chunksN (Some p) As (i_wszA is')) is'
                   /\ bytes_at asegs m' Q (to_bytes (zstore old 0 bs0)))
                /\ Permutation (rt_live RT Σ') (i_chunksN (Some p) As (i_wszA is') ++ base) /\ rt_frames RT Σ' = rt_frames RT Σ
                /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                /\ rt_credit RT Σ - mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ')).
    - intros PMc FD MS.
      exact (HSPL PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w
               base inp old is aout p1 p2 lo RFL FD MS H0 H1 H2 PUB ZR LVE SOK ENV UW CBYT CRNG INCP UBYT LUC U0 INU SEPCU
               T1 T2 T3 T4 LVM CRED EWA).
    - intros Σ2 PMc p c Hc. cbv beta zeta in Hc. destruct Hc as (Σ' & p1' & p2' & ni' & TR & Hc).
      exists Σ'. split; [| exact TR]. revert Hc. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs0] rc].
      intros (HA & HW & HL & HF & HS & HV & HC).
      eapply ASTA_conseq; [exact HA|]. intros ms Hms. exists p1', p2', ni'.
      split; [exact Hms|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV|].
      rewrite EWA in HC. exact HC. }
  intros r s' Σ' ms' (p & -> & SO & p1' & p2' & ni' & HP).
  exists p. split; [reflexivity|]. unfold inflG_post. split; [exact SO|]. exists p1', p2', ni'.
  revert HP. rewrite EWA. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs0] rc].
  intros (HM & HL & HF & HS & HV & HC). split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|].
  split; [exact HV| exact HC].
Qed.

(** the arm that does not allocate: the top whole, the caller's result *)
Theorem inflate_JgA_noask : forall {B : Type} (b : B),
  forall R : zrepsA, Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA.zr_iA ->
  forall (fl : Z) (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  inflG_pre R fl Σ ra sp gp tp s0 a0 a1 m S P Q As w base inp old is aout p1 p2 lo ->
  i_wantsPA_fl fl inp is aout w = false ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret b) s
    (fun r s' Σ' ms' => r = b
       /\ inflG_post R fl Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q As w base inp old is aout s w s' Σ' ms')
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).
Proof.
  intros B b R RD fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S P Q As w base inp old is aout p1 p2 lo st.
  intros (RFL & H0 & H1 & H2 & PUB & ZR & LVE & SOK & ENV & UW & CBYT & CRNG & INCP & UBYT & LUC & U0 & INU & SEPCU & T1 & T2 & T3
    & T4 & LVM & CRED) EWA.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgA.inflate_proofG_rgT RT AF SM0 MCPY ADLER32 LOOPF R RD) as HTOP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_inflate_top_rgA.inflate_cpsG_rgRT in HTOP. specialize (HTOP fl Σ).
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
                /\ Permutation (rt_live RT Σ') (i_chunksN w' As (i_wszA is') ++ base) /\ rt_frames RT Σ' = rt_frames RT Σ
                /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                /\ rt_credit RT Σ - 0 <= rt_credit RT Σ')
           (fun Σ' => forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo)).
  - intros PMc FD MS. eapply cps_conseq.
    { exact (HTOP PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w
               base inp old is aout p1 p2 lo RFL FD MS H0 H1 H2 PUB ZR LVE SOK ENV UW CBYT CRNG INCP UBYT LUC U0 INU SEPCU
               T1 T2 T3 T4 LVM CRED EWA). }
    { intros c Hc. exact Hc. }
    intros c (Σ' & w' & p1' & p2' & ni' & TR & Hc). exists Σ'. split; [| exact TR].
    revert Hc. rewrite EWA. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
    intros (HA & HW & HL & HF & HS & HV & HC).
    eapply ASTA_conseq; [exact HA|]. intros ms Hms. exists w', p1', p2', ni'.
    split; [exact Hms|]. split; [exact HW|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|].
    split; [exact HV| exact HC].
  - intros Σ' ms' _ TR. exact TR.
  - intros Σ' ms' HP _. apply JM_ret. destruct HP as (w' & p1' & p2' & ni' & HP).
    split; [reflexivity|]. unfold inflG_post. split; [reflexivity|]. exists p1', p2', ni'.
    revert HP. rewrite EWA. destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc].
    intros (HM & HW & HL & HF & HS & HV & HC). subst w'.
    split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV| exact HC].
Qed.
End INFLJG.
