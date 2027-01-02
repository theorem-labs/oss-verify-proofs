(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcHpA.v (replay 0) by           's relabel_a1 + repath_a1, then two hand lines (                 ):       one settings line, #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         );      one settings line, #[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false), the value its imports read (      zf1). Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, piece Z6;           item 2): THE zc HEAP-READ PREMISE HPZ, the twin of g-residue's
   DUA/Zi/A_infwHPA.HPI that admits inflate's objects inside a LIVE FAKE FRAME of the caller's list. uncompress2's
   z_stream (and its 1-byte buf) sit in its class-2 fake frame, which A_infwHPA.hctxI's `InflA_ItBra.ia_fkapart` (every
   range LMEMA reads apart from the whole fake region) excludes (g-residue       ). The J6A loop
   (InflLoopTH6a.inf_loop_simATH) is generic in its heap-read premise, and only the TABLE / LENLENS / CODELENS arms read
   it, through HP_mf / ITC / LENH (A_infwDispI), so HPZ plugs into the laid loop with no laid file changed.
   - [fkin_lbZ v a n]: every byte of [a, a + n) lies in a live fake frame of ca_LB v, or is the shadow of such a byte:
     exactly the part of InflCtx6a.keepA (r9) that MFRAMEA's scratch exception and inflate_table's call (fk_keep_out,
     InflA_ItBra r3) already keep.
   - [ia_fkapartZ v L]: InflA_ItBra.ia_fkapart's ranges, each apart from fake_out L OR fkin_lbZ.
   - [hctxZ] / [HPZ]: hctxI / HPI with ia_fkapartZ in place of ia_fkapart, nothing else changed.
   - [ia_fkapartZ_of] / [hctxZ_of] / [HPZ_of]: the fa forms imply the zc ones (the left disjunct).
   This file: the statements and the embeddings. ITC_Z / HP_mf_Z / LENH_Z / HPZ_entry and the zc ArmsTH follow.
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a FrameA ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Callee6iaF ItRec6a InflCtx6a InflA_G4Sa InflA_ItBra InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                the value its imports read (      zf1), stated text-locally *)
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(** every byte of [a, a + n) in a live fake frame of the caller's list, or the shadow of such a byte *)
Definition fkin_lbZ (v : icvA) (a n : Z) : Prop :=
  forall x, a <= x < a + n ->
    ABase.in_fake (ca_LB v) x \/ (exists x', ABase.in_fake (ca_LB v) x' /\ x = shadow_of x').

(** the z_stream's and the output's ranges and their shadow ranges: the only objects a live fake frame may hold *)
Definition zpp_rngZ (v : icvA) (a n : Z) : Prop :=
  (ca_ZP v <= a /\ a + n <= ca_ZP v + 112) \/ (ca_P0 v <= a /\ a + n <= ca_P0 v + ca_NO v)
  \/ (shadow_of (ca_ZP v) <= a /\ a + n <= shadow_of (ca_ZP v) + Z.of_nat (nshz (ca_ZP v) 112))
  \/ (0 < ca_NO v /\ shadow_of (ca_P0 v) <= a /\ a + n <= shadow_of (ca_P0 v) + Z.of_nat (nshz (ca_P0 v) (ca_NO v))).

(** InflA_ItBra.ia_fkapart's ranges, each apart from the fake region and its shadow, or (the z_stream, the output and
    their shadow only) inside live fake frames *)
Definition ia_fkapartZ (v : icvA) (L : ABase.alayout) : Prop :=
  forall a n, (ia_rdn v a n \/ (fa_ofA (ca_sp v) <= a /\ a + n <= ca_sp v)
               \/ (a = ca_CSP v - IA_CSTK /\ n = IA_CSTK)
               \/ (a = shadow_of (ca_CSP v - IA_CSTK) /\ n = Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))) ->
    disj_franges (fake_out L) a n \/ (zpp_rngZ v a n /\ fkin_lbZ v a n).

Lemma ia_fkapartZ_of : forall v L, ia_fkapart v L -> ia_fkapartZ v L.
Proof. intros v L H a n Hr. left. exact (H a n Hr). Qed.

Section HPZ.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** A_infwHPA.hctxI with ia_fkapartZ *)
  Definition hctxZ (v : icvA) (RNG : footprint) : Prop :=
    itb_cst (ca_L v) (ca_LB v) (ca_CSP v) (ca_S v) (getr (ca_R0 v) 4)
    /\ itb_fp (ca_L v) RNG
    /\ (forall x, in_franges (fake_out (ca_L v)) x -> ~ (ca_NF v + 56 <= x < ca_NF v + 64) -> in_franges (ca_SCR v) x)
    /\ ia_fkapartZ v (ca_L v)
    /\ ((forall a', ca_NF v <= a' < ca_NF v + IA_NFR -> ABase.in_fake (ca_LB v) a')
        \/ (disj_franges (fake_out (ca_L v)) (shadow_of (ca_NF v)) 8 /\ disj_franges (fake_out (ca_L v)) (ca_NF v) IA_NFR))
    /\ Forall (fun iv => fst iv < snd iv ->
                 AMalloc_iface.aclient_range CI (ca_LB v) (ATOP + 4096) (fst iv) (snd iv - fst iv)) (ia_mf_ivls v)
    /\ (forall x, in_franges (ca_SCR v) x -> in_franges (fake_out (ca_L v)) x).

  (** A_infwHPA.HPI with hctxZ *)
  Definition HPZ (v : icvA) (RNG : footprint) (M : word -> option byte) : Prop :=
    hctxZ v RNG /\ exists st, itb_mem AHEAPa (ca_L v) RNG st (ca_LB v) (ca_CSP v) M.

  Lemma hctxZ_of : forall v RNG, A_infwHPA.hctxI AI v RNG -> hctxZ v RNG.
  Proof.
    intros v RNG (C1 & C2 & C3 & C4 & C5 & C6 & C7).
    refine (conj C1 (conj C2 (conj C3 (conj (ia_fkapartZ_of _ _ C4) (conj C5 (conj C6 C7)))))).
  Qed.

  Lemma HPZ_of : forall v RNG M, A_infwHPA.HPI AI v RNG M -> HPZ v RNG M.
  Proof. intros v RNG M (H & S). exact (conj (hctxZ_of v RNG H) S). Qed.
End HPZ.
End FXG.
