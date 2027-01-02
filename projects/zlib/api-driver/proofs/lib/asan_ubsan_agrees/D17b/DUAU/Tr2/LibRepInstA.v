(*                      (                  ;            's YES          , the     's word           /          ; api r2         ,
   ASAN+UBSAN pin             82286177, lps         ):                            , the AU twin of the 11-15 Both text below, by the shared
                  (                               +                , then               ).
   RETARGET r1: none.                wrote a .rt identical to the port: the text names no image value. 
   PROVISIONAL (    ): built over my published, unplaced Zi/ZiRepLawsA           *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate (the ASan librep instance, r0,           ): LibRepA's laws for the CONCRETE representation
   librepA (srep_defA, ZiRepA.srep_infA, ZtRepA.trepA, ZtRepA.tfpA), the twin of                 srep_defA (            's
   ZdRepA, not written yet) stays a Section variable with its two laws, the only srep_defA laws rep_lawsA uses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section Inst.
  Variable srep_defA : (word -> option byte) -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis SDF : LibRepA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SDM : LibRepA.SREP_DEF_MAP_A srep_defA.

  (** the concrete library representation *)
  Definition librepC_A := LibRepA.librepA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Definition librepC_AH (HA : Z -> option Z) := LibRepA.librepAH srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA.

  Theorem rep_lawsA_inst : LibRepA.rep_lawsA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Proof.
    exact (conj SDF (conj ZiRepLawsA.srep_infA_frame (conj SDM (conj ZiRepLawsA.srep_infA_map
             (conj ZtRepLawsA.trepA_frame (conj ZtRepLawsA.trepA_fp (conj ZtRepLawsA.trepA_arena
             (conj ZtRepLawsA.trepA_cells (conj ZtRepLawsA.trepA_begin ZtRepLawsA.trepA_t))))))))).
  Qed.

  Theorem lib_lawsA_inst : LibRepA.lib_lawsA librepC_A LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_A_ok _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lib_lawsAH_inst : forall HA, LibRepA.lib_lawsA (librepC_AH HA) LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_AH_ok _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lr_fileAH_inst : forall HA, LibRepA.lr_file_stmtA (librepC_AH HA).
  Proof. exact (LibRepAP.LR_FILE_AH_ok _ _ _ _ rep_lawsA_inst). Qed.
End Inst.
