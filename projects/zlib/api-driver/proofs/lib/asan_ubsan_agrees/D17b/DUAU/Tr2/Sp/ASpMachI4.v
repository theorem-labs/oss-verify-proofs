(*                         (                   ;            's hand-over       ; api r2          ASAN+UBSAN, pin            
   82286177, lps         ): D17b/DUAU/Tr2/Sp/ASpMachI4.v, THE AU arm machine at LIB / LibRepA.hpA (RA-1 edition 2).
   Statement APPROVED by                               (design (a)-(c): this ONE text now; ASpMachI4a / I4b / I4c and
   ASpMachTac NO AU TWIN; ASpMachI / ASpMachFkI / ASpMachI3 after C-INST / C-SER / C-ZINST; AI free; KD .. SN hypotheses here).
   r2 shape (vs the 11-15 Both ASpMachI4 / I4a / I4b / I4c / Tac / I2,            's ctree drafts 53b2e0b6 ..): in r2 each arm is
   a ROW proof of AU_Akk_stmt (                , edition 2, already at LIB / hpA), so the arms enter as the hypotheses
   A00 .. A26 (arm_machA has no arm-27 field) instead of the 11-15 laid arm theorems applied at the instance; ASpMachI2's
   assembly is folded in. The librep laws come from LibRepAP.LIB_LAWS_A_ok at the representation owners' laws REPL; the
   ASan layer's from LAWS (Sites.AsanLawsA_r2); the RELRO cells' two laws (RelroCellsA's), the two destructors and the six
   serializers (ASpMachI3's, at the instance, once C-SER / C-ZINST exist) are hypotheses here, each word for word the
   arm_machA field at LIB. AI, glob_shzA, exit_kitA, zser_def / zser_inf and the rest stay free, as in AU_Akk ed.2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP RelroLawsA A_hclearA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A00 AU_A01 AU_A02 AU_A03 AU_A04 AU_A05 AU_A06 AU_A07 AU_A08 AU_A09 AU_A10 AU_A11 AU_A12 AU_A13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A14 AU_A15 AU_A16 AU_A17 AU_A18 AU_A19 AU_A20 AU_A21 AU_A22 AU_A23 AU_A24 AU_A25 AU_A26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section MachI4.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the arms: the row statements, RA-1 edition 2 (at LIB / hpA); the row proofs discharge them *)
  Hypothesis A00 : AU_A00.AU_A00_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A01 : AU_A01.AU_A01_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A02 : AU_A02.AU_A02_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A03 : AU_A03.AU_A03_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A04 : AU_A04.AU_A04_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A05 : AU_A05.AU_A05_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A06 : AU_A06.AU_A06_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A07 : AU_A07.AU_A07_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A08 : AU_A08.AU_A08_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A09 : AU_A09.AU_A09_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A10 : AU_A10.AU_A10_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A11 : AU_A11.AU_A11_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A12 : AU_A12.AU_A12_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A13 : AU_A13.AU_A13_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A14 : AU_A14.AU_A14_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A15 : AU_A15.AU_A15_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A16 : AU_A16.AU_A16_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A17 : AU_A17.AU_A17_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A18 : AU_A18.AU_A18_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A19 : AU_A19.AU_A19_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A20 : AU_A20.AU_A20_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A21 : AU_A21.AU_A21_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A22 : AU_A22.AU_A22_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A23 : AU_A23.AU_A23_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A24 : AU_A24.AU_A24_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A25 : AU_A25.AU_A25_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Hypothesis A26 : AU_A26.AU_A26_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  (** the representation owners' laws (ZdRepA / ZiRepA / ZtRepA): with LibRepAP.LIB_LAWS_A_ok, every librep law *)
  Hypothesis REPL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  (** the ASan layer's laws (R3 /     /     one home) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the RELRO cells' laws (RelroCellsA's, open) *)
  Hypothesis GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the two destructors at LIB (arm_machA's am_kill_defA / am_kill_infA, word for word; ASpMachI3's at the instance) *)
  Hypothesis KD : forall F d i z ds pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) ->
    kill_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis KI : forall F d i z st pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) ->
    kill_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END (zkill_inf z st) pv F i d.
  (** the six serializer statements at LIB (arm_machA's am_ser_*A, word for word; ASpMachI3's at the instance) *)
  Hypothesis SD : ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA zser_def).
  Hypothesis SI : ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_inf_streamfA zser_inf).
  Hypothesis SR : ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Hypothesis SZ : ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Hypothesis SF : ser_refuse_stmtA LIB HPA AI glob_shzA exit_kitA.
  Hypothesis SN : ser_none_stmtA LIB HPA AI glob_shzA.

  (** am_stepA's 25 arms, one sentence per arm (   ) *)
  Lemma am_step_I : forall k, (k < 28)%N -> k <> 27%N -> k <> 2%N -> k <> 22%N ->
    arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB HPA AI glob_shzA exit_kitA k.
  Proof.
    intros k Hk H27 H2 H22.
    assert (CASES : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N \/ k = 9%N
                    \/ k = 10%N \/ k = 11%N \/ k = 12%N \/ k = 13%N \/ k = 14%N \/ k = 15%N \/ k = 16%N \/ k = 17%N \/ k = 18%N
                    \/ k = 19%N \/ k = 20%N \/ k = 21%N \/ k = 22%N \/ k = 23%N \/ k = 24%N \/ k = 25%N \/ k = 26%N \/ k = 27%N) by lia.
    destruct CASES as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
      subst k.
    - exact A00. - exact A01. - exfalso; apply H2; reflexivity. - exact A03. - exact A04. - exact A05. - exact A06.
    - exact A07. - exact A08. - exact A09. - exact A10. - exact A11. - exact A12. - exact A13.
    - exact A14. - exact A15. - exact A16. - exact A17. - exact A18. - exact A19. - exact A20.
    - exact A21. - exfalso; apply H22; reflexivity. - exact A23. - exact A24. - exact A25. - exact A26.
    - exfalso; apply H27; reflexivity.
  Qed.

  (** THE arm machine at LIB / hpA *)
  Theorem arm_machI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.arm_machA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB HPA AI glob_shzA exit_kitA.
  Proof.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ REPL)
      as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof LAWS as LW. destruct LW as [_ _ GSF AFI ABU _ _ ADC AER _ GSS AAX _].
    constructor.
    - exact L1. - exact L2. - exact L3. - exact L4. - exact L5. - exact L6. - exact L7. - exact L8.
    - exact L9. - exact L10. - exact L11. - exact L12. - exact L13. - exact L14. - exact L15.
    - exact GSF. - exact AFI. - exact ABU. - exact ADC. - exact AER. - exact GOTSTD. - exact STDC. - exact AAX. - exact GSS.
    - exact am_step_I. - exact A02. - exact A22.
    - exact KD. - exact KI.
    - exact SD. - exact SI. - exact SR. - exact SZ. - exact SF. - exact SN.
  Qed.
End MachI4.
