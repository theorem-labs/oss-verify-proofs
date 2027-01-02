(* The top spine of the AU arm machine, ONLY
     Theorem j1_spine : AU_TopSpine.AU_TopSpine_stmt RESV
   by SpineA.spineA at the instance (librep := LIB, hp := LibRepA.hpA, AI := ASpMachI.AI_I,
   glob_shzA := GlobShzTopA.glob_shzTopA, exit_kitA := ASpMachI3.EKA):
   - AMA := ASpMachI4.arm_machI4 with A00 .. A26 := the arm lemmas arm<k>_I of ASpMachI4a (arms 0-9), ASpMachI4b
     (arms 10-18) and ASpMachI4c (arms 19-26), REPL := LibRepFullA.rep_lawsA_full, LAWS := ASpSegI.LAWS_I,
     GOTSTD / STDC := RelroCellsA.got_std_lawA_ok / stdc_lawA_ok, KD / KI := ASpMachI3.KD_I RESV / KI_I RESV,
     SD .. SN := ASpMachI3.SD_I .. SN_I;
   - MUT := ASpMachI4c.arm27_mut_I, BKM / BKKM := ASpMachI4c.BK27_I / BKK27_I;
   - EKP LAWS SMALLOC TRAMPX MSETF FREL RTMS HSM0 HSM3 VSN HCHK HSNAP SNPN FWR := ASpSegI's <hyp>_I, with its premises
     FS_VSN / FS_SNPN := ASpMachI4a.VSNP_I / SNP_I and FS_SD .. FS_SN := ASpMachI3.SD_I .. SN_I.
   Closed here: the deflateSetDictionary statement (ZdSetDictA15.deflateSetDictionary_stmtA_okA), the deflateInit2
   statement (ZdInitTopA2.deflateInit2_A), arm 4's avail_in law (ZdParamsAv0I.av0_paI), arm 27's mutate row (MutI.MUT27_I),
   and the note-counters, hook, push, inflateSync and zib premises by ASpMachI5's exports.
   The Section hypotheses (7) are, in the order of first use, the two arm premises with no closer yet (zc_libDA of arm 1,
   inflate of arm 20) and the in-flight premises of the ASpMachI5 exports (DRUN, SMFK1, ISYNC, MCPYM, SMFK2). Each one's TYPE
   is taken from the lemma that uses it (`premK` of its type at rc RESV), so it is that premise word for word. Proof using
   pins the arity. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA ArmBudA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA RelroCellsA A_hclearA ASpMach GlobShzTopA.
(* one module per Require sentence (the joint Requires were slow to load) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require SpineA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpSegI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A04_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require MutI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_proof AU_A06_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A07_proof AU_A08_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A01_proof AU_A02_proof AU_A03_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_TopSpine.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
Open Scope Z_scope.

#[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
#[local] Abbreviation GSZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA.
#[local] Abbreviation EKA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI3.EKA.
#[local] Abbreviation ZSD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD.
#[local] Abbreviation ZSI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI.
#[local] Abbreviation D2I := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitTopA2.deflateInit2_A).

(** [premK T]: the K-th premise of a chain of non-dependent arrows T *)
Local Ltac prem1 T := lazymatch T with ?P -> _ => exact P end.
Local Ltac prem2 T := lazymatch T with _ -> ?P -> _ => exact P end.

Module I4a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.
Module I4b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4b.
Module I4c := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4c.
Module I3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI3.
Module I2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpSegI.
Module I5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.

Section J1.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).

  (** the open premises, in the order of first use: an arm lemma's premise with no closer yet is typed by that arm premise; an
      in-flight premise of an ASpMachI5 export is typed by that export's premise *)
  Hypothesis PS_zc_libDA : ltac:(let T := type of (@I4a.arm1_I rc RESV) in prem1 T).
  Hypothesis DRUN : ltac:(let T := type of (@I5.HKG_I rc RESV) in prem1 T).
  Hypothesis SMFK1 : ltac:(let T := type of (@I5.HKG_I rc RESV) in prem2 T).
  Hypothesis PS_inflate_stmtA : ltac:(let T := type of (@I4c.arm20_I rc RESV) in prem1 T).
  Hypothesis ISYNC : ltac:(let T := type of (@I5.ST_A22_I rc RESV) in prem1 T).
  Hypothesis MCPYM : ltac:(let T := type of (@I5.PS_zib_I rc RESV) in prem1 T).
  Hypothesis SMFK2 : ltac:(let T := type of (@I5.PS_zib_I rc RESV) in prem2 T).

  Theorem j1_spine : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_TopSpine.AU_TopSpine_stmt RESV.
  Proof using rc RESV PS_zc_libDA DRUN SMFK1 PS_inflate_stmtA ISYNC MCPYM SMFK2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_TopSpine.AU_TopSpine_stmt.
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SpineA.spineA rc RESV ZSA ZKDA ZKIA ZSD ZSI LIB HPA AI GSZ EKA
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4.arm_machI4 rc RESV ZSA ZKDA ZKIA ZSD ZSI AI GSZ EKA
         (@I4a.arm0_I rc RESV)
         (@I4a.arm1_I rc RESV PS_zc_libDA)
         (@I4a.arm2_I rc RESV PS_zc_libDA)
         (@I4a.arm3_I rc RESV)
         (@I4a.arm4_I rc RESV (@I5.HKG_I rc RESV DRUN SMFK1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsAv0I.av0_paI)
         (@I4a.arm5_I rc RESV)
         (@I4a.arm6_I rc RESV (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdSetDictA15.deflateSetDictionary_stmtA_okA rc))
         (@I4a.arm7_I rc RESV)
         (@I4a.arm8_I rc RESV)
         (@I4a.arm9_I rc RESV)
         (@I4b.arm10_I rc RESV (D2I rc AI RESV) (@I5.PS_push_I rc RESV DRUN SMFK1))
         (@I4b.arm11_I rc RESV (D2I rc AI RESV))
         (@I4b.arm12_I rc RESV (D2I rc AI RESV))
         (@I4b.arm13_I rc RESV (D2I rc AI RESV))
         (@I4b.arm14_I rc RESV)
         (@I4b.arm15_I rc RESV)
         (@I4b.arm16_I rc RESV)
         (@I4b.arm17_I rc RESV)
         (@I4b.arm18_I rc RESV)
         (@I4c.arm19_I rc RESV)
         (@I4c.arm20_I rc RESV PS_inflate_stmtA (@I5.PS_note_counters_I rc RESV))
         (@I4c.arm21_I rc RESV)
         (@I4c.arm22_I rc RESV (@I5.ST_A22_I rc RESV ISYNC))
         (@I4c.arm23_I rc RESV)
         (@I4c.arm24_I rc RESV (@I5.PS_zib_I rc RESV MCPYM SMFK2))
         (@I4c.arm25_I rc RESV)
         (@I4c.arm26_I rc RESV)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
         I2.LAWS_I
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok
         (@I3.KD_I rc RESV) (@I3.KI_I rc RESV) I3.SD_I I3.SI_I I3.SR_I I3.SZ_I I3.SF_I I3.SN_I)
      (@I4c.arm27_mut_I rc RESV (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MutI.MUT27_I rc RESV))
      I2.EKP_I
      (@I4c.BK27_I rc RESV) (@I4c.BKK27_I rc RESV)
      I2.LAWS_I I2.SMALLOC_I I2.TRAMPX_I I2.MSETF_I I2.FREL_I I2.RTMS_I I2.HSM0_I I2.HSM3_I
      (I2.VSN_I I4a.VSNP_I)
      (I2.HCHK_I RESV I4a.VSNP_I I3.SD_I I3.SI_I I3.SR_I I3.SZ_I I3.SF_I I3.SN_I)
      (I2.HSNAP_I RESV I4a.VSNP_I I3.SD_I I3.SI_I I3.SR_I I3.SZ_I I3.SF_I I3.SN_I)
      (I2.SNPN_I I4a.SNP_I)
      I2.FWR_I).
  Qed.
End J1.

