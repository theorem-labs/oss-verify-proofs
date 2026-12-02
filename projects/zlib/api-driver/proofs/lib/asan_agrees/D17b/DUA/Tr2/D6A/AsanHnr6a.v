(*             (            ;     speed edition 3, SUPERSEDES         ): proof only: LiaFastL step 3, text-local, its
   override first trying lia over the arithmetic facts alone (LiaFastL.prune_arith_ctx), LiaFastL.lia_fast the fallback *)
(*             (            ;     speed edition, SUPERSEDES         ): hnr_run6aF_ok's premise sweep as one guarded
   Ltac sentence per premise (first its own closing branch, from a       of the 11-15 sweep), and keep-arithmetic
   first tries for two lias; proof only *)
(*             (            ,    ): retarget_r5 (AddrA): its AUTO name (handle_no_return's entry pc); the three LEFT
   no-symbol literals (l.75-77) by meaning, as r2 AHnrW states ahnr_body's premises: G90's .data.rel.ro word holding 1 as
   AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1, X10's word as AddrA.a___asan_handle_no_return_1 *)
(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a887a5fb36bd62b029bc742291168fd1 *)
(* mmap-port (A-RT, handle_no_return,           ): D6A/CalleeHnr6a.hnr_run6aF from the walk D6A/AHnrW.ahnr_body.
   The walk's cells come out of AHEAP_P AHI (AREP's runtime cells and thread record, AFAKE's needs_gc_ byte), the image
   words from the image (the .got word in the RELRO page, the rodata word), the footprint facts from arng and the
   caller's fpA facts. The post's heap facts: the walk's writes outside the needs_gc_ byte lie in the stack and its
   shadow, which AHI_frame accepts; with no fake stack the byte is unchanged, with one the predicate is AHEAP_P_ngc of
   the memory with the byte reset. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstance. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require FsKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanStrlen6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ThreadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeHnr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import AHnrW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::=
  first [ solve [LiaFastL.prune_arith_ctx; LiaFastL.lia_fast] | LiaFastL.lia_fast ].
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module FA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_arep.
Module AR := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARep.
Module AHP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AHeapP.
Module AIN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstance.
Module AINF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.
Module AIM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceM.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.
Module ALY := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ALayout.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.
Module FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.FsKit.
Module MG := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.IK.MstepsGrows.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AUB21.RegsEqv0.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanMemset6a.
Module ST6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanStrlen6a.

Lemma hnr_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

(*             (    speed): hnr_run6aF_ok's premise sweep (the 11-15 branch order) as one Ltac, the proof's hypothesis
   names its parameters; the fallback of each premise sentence, which first tries that premise's own closing branch (the
   failed tries of the other rng branches, 77 s, are what the per-premise branch skips) *)
Local Ltac hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV :=
  first [ reflexivity | exact MI | exact STK | exact INI | exact G90 | exact X10 | exact TK1 | exact TK2
        | exact TP88' | exact TS | exact CT | exact TH1 | exact TH2 | exact TH72 | exact NGC | exact PC | exact SHW
        | exact A1
        | (destruct FSV as [-> | ->]; [left; reflexivity | right; split; [lia | reflexivity]])
        | (lazymatch goal with |- rng _ _ _ => idtac end;
           first [ (eapply rng_sub'; [exact RLO | lia])
                 | (eapply rng_sub'; [exact A1 | rewrite ?TPV; unfold ATP, ATSD; lia])
                 | (eapply rng_sub'; [exact A2 | lia])
                 | (eapply rng_sub'; [exact A3 | lia])
                 | (eapply rng_sub'; [exact A7 | lia])
                 | (eapply rng_sub'; [exact RSHL | unfold shad, shlen, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
                                           change (2 ^ 3) with 8; Z.div_mod_to_equations; lia]) ])
        | eassumption
        | (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia)
        | (unfold AFI.FAKESZ, KLS in *; lia)
        | (eapply rng_sub'; [exact RLO | lia])
        | (eapply rng_sub'; [exact A1 | rewrite ?TPV; unfold ATP, ATSD; lia])
        | (eapply rng_sub'; [exact A2 | lia])
        | (eapply rng_sub'; [exact A3 | lia])
        | (eapply rng_sub'; [exact A7 | lia])
        | (eapply rng_sub'; [exact RSHL | unfold shad, shlen, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
                                           change (2 ^ 3) with 8; Z.div_mod_to_equations; lia]) ].
(* keep only the Z-arithmetic facts (with their negations / conjunctions / disjunctions) before one lia *)
Local Ltac hnr_is_arith T :=
  lazymatch T with
  | ?A /\ ?B => hnr_is_arith A; hnr_is_arith B
  | ?A \/ ?B => hnr_is_arith A; hnr_is_arith B
  | ~ ?A => hnr_is_arith A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac hnr_keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif hnr_is_arith T then fail else clear H
         end.

Section CANSEC1. Context {rc : runConstT}.

Theorem hnr_run6aF_ok : hnr_run6aF.
Proof.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    FR fc fs lo junk AHP0 (TH72 & FSV) MI SPLO SPHI MAP TP SHW LOB LO8 RLO RSHL.
  pose proof AHP0 as (ALO & ARNG & (X & ARP & BL) & HFK). cbn [AIN.AHI AR.ah_fake] in HFK.
  destruct (FA.AREP_cells _ _ _ L st X m ARP) as (GOT & SHBASE & TK1 & TK2 & INI & LAY & TP88 & TS & CT & RR).
  pose proof ARP as (_ & RT & _ & ATH & _). unfold AR.arep_rt in RT. decompose [and] RT. clear RT.
  destruct ATH as (TH1 & TH2 & _).
  pose proof HFK as (G & CE & HNT & LOG & NGC & DC1 & DC2 & FL & LV).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof (ALY.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof (ALY.alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4). pose proof (ALY.alayout_t_lin L ALO) as (TL5 & _).
  pose proof (ALY.alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
  pose proof (ALY.ao_stack L ALO) as (_ & TOP4 & _).
  atop_facts.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  set (B := hnr_bottom (bv_unsigned sp)) in *.
  assert (BB : B <= bv_unsigned sp - 4160 /\ bv_unsigned sp - 8256 < B /\ B mod 4096 = 0)
    by (subst B; unfold hnr_bottom; Z.div_mod_to_equations; lia).
  assert (STK : Frame.stk asegs m (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAP | lia | lia]. }
  assert (G90 : ro_cells asegs m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 [C8 (Z_to_bv 64 1)]).
  { exact (proj1 (FA.relro_word m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 1 RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity))). }
  assert (X10 : ro_cells asegs m AddrA.a___asan_handle_no_return_1 [C8 (Z_to_bv 64 XV)]).
  { apply ST6.am_ro_word; [exact MI | vm_compute; reflexivity | lia | lia]. }
  assert (PC : poison_cells m)
    by (unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ /\ _ => split; [eassumption|] end); eassumption).
  assert (TPV : bv_unsigned tp = ATP) by (subst tp; apply MState.unsigned_lit; unfold ATP; lia).
  assert (TP88' : rw_cells asegs m (bv_unsigned tp + -88) [C8 (Z_to_bv 64 ATSD)])
    by (rewrite TPV; replace (ATP + -88) with ATP88 by (unfold ATP, ATP88; lia); exact TP88).
  pose proof G2 as G2'. unfold ablk, AIMG_HI, KLS in G2'.
  unfold sclr, KLS in TL1, CL1.
  (* the walk at the caller's footprint *)
  assert (K : evtF asegs RNG
      (ahnr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc B (al_top L - B) fs (al_fake L + 96)
         (bv_unsigned sp - 4096) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrA.f___asan_handle_no_return) fc None m (seg_rom asegs))).
  { eapply (ahnr_body RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              FR fc m (bv_unsigned sp - 4096) ATSD (al_ctx L) (al_t L) (al_top L) (al_bot L) fs (al_fake L + 96) B junk).
    first [ (reflexivity) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact MI) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact STK) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact INI) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact G90) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact X10) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TK1) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TK2) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TP88') | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TS) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact CT) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TH1) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TH2) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact TH72) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (destruct FSV as [-> | ->]; [left; reflexivity | right; split; [lia | reflexivity]]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact NGC) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact PC) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact SHW) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eassumption) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (unfold AFI.FAKESZ, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (unfold AFI.FAKESZ, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (rewrite ?TPV; unfold ATP, ATSD, AIMG_HI, KLS in *; lia) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (exact A1) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact RLO | lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact A1 | rewrite ?TPV; unfold ATP, ATSD; lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact A1 | rewrite ?TPV; unfold ATP, ATSD; lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact A3 | lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact A2 | lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact A7 | lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ].
    first [ (eapply rng_sub'; [exact RSHL | unfold shad, shlen, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia]) | hnr_sw MI STK INI G90 X10 TK1 TK2 TP88' TS CT TH1 TH2 TH72 NGC PC SHW A1 FSV RLO A2 A3 A7 RSHL TPV ]. }
  destruct K as (ms2 & RUN & Q).
  (* the memory grows along the run (through        's register-form bridge, onto Part D's msteps) *)
  destruct (RE.mstepsF_eqv0 asegs RNG _ _ RUN _ (hnr_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold ahnr_post in Q.
  destruct Q as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM
                 & MI' & ST' & SHZ & NGB).
  cbn [ms_mem MS] in GROW.
  (* the walk's writes, without the needs_gc_ byte: the stack and its shadow, which the heap interface accepts *)
  assert (CW : Forall (fun iv => AMI.aclient_range AIM.aci_I LB (ATOP + 4096) (fst iv) (snd iv - fst iv))
                 [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen (al_top L - B))]).
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd].
    - left. left. lia.
    - right. right. left. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      first [ (hnr_keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]. }
  unfold hnr_post. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. cbn zeta.
  fold B.
  split; [reflexivity|].
  split.
  { intros x Hx. apply MU. cbn [Frame.outside]. unfold StackA.stk_out in Hx. cbn [app MemRel.in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; first [ (hnr_keep_arith; lia) | lia ]. }
  split; [exact GROW|].
  split; [exact MI'|].
  split; [exact SHZ|].
  destruct FSV as [FS0 | FSF].
  - (* no fake stack: the byte kept its 0, so only the stack and its shadow changed *)
    left. split; [exact FS0|].
    destruct NGB as [(_ & NG0) | (FS2 & _)]; [| exfalso; subst fs; lia].
    assert (MU2 : Frame.munch [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen (al_top L - B))] m m').
    { intros x Hx. destruct (Z.eq_dec (bv_unsigned x) (al_fake L + 96)) as [E | NE].
      - rewrite <- (MState.Z_to_bv_bv_unsigned x), E. change (Z_to_bv 64 (al_fake L + 96)) with (wa (al_fake L + 96)).
        rewrite (FK.rw_C1_high m' _ _ NG0), (FK.rw_C1_high m _ _ NGC) by lia. reflexivity.
      - apply MU. cbn [Frame.outside] in Hx |- *. destruct Hx as (OX1 & OX2 & _). repeat split; try exact I; lia. }
    exact (AINF.AHI_frame L RNG st LB m m' _ AHP0 MU2 WM CW).
  - (* the fake stack's needs_gc_ is now 1: AHEAP_P holds of the memory with that byte reset *)
    right. split; [exact FSF|].
    destruct NGB as [(FS2 & _) | (_ & NG1)]; [exfalso; subst fs; unfold ablk, AIMG_HI in G2; lia|].
    exists (fun x => if bv_eqb x (wa (al_fake L + 96)) then m x else m' x).
    split; [| split].
    + apply (AINF.AHI_frame L RNG st LB m _ [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen (al_top L - B))] AHP0); [| | exact CW].
      * intros x Hx. destruct (bv_eqb x (wa (al_fake L + 96))) eqn:E; [reflexivity|].
        apply MU. cbn [Frame.outside] in Hx |- *. destruct Hx as (OX1 & OX2 & _).
        assert (NE : bv_unsigned x <> al_fake L + 96).
        { intros Hu. assert (x = wa (al_fake L + 96)) as Hx'
            by (rewrite <- (MState.Z_to_bv_bv_unsigned x), Hu; reflexivity).
          rewrite Hx', bv_eqb_refl in E. discriminate. }
        repeat split; try exact I; lia.
      * intros x Hx. unfold wview in *. destruct (bv_eqb x (wa (al_fake L + 96))) eqn:E; [exact Hx|].
        apply WM in Hx. exact Hx.
    + intros x Hx. replace (bv_eqb x (wa (al_fake L + 96))) with false; [reflexivity|].
      symmetry. apply bv_eqb_neq. exact Hx.
    + exact (FK.rw_C1_high m' _ _ NG1 ltac:(unfold ablk, AIMG_HI in G2; lia)).
Qed.

End CANSEC1.
