(*                             (r2 of this file,             no copied image-free definitions): THEME FILE LibRepGz_r2 (       
      ,    ): librep facts about the deflate streams' gz headers that the 11-15 proofs took from the concrete library invariant
   and that are not arm_machP fields. Proof owner:        
   - LR_GZNUL_r2: 11-15 D17b/DP/Sp/P_dquery.v l.255, the arm-11 Section hypothesis
       GZNUL : forall m d ps LA LBL HA, LIBX m d ps LA LBL HA -> ZtInvU.DEF_GZHEAD_NUL d
     ("INTERIM, as the call form A11P: ZtInvU.DEF_GZHEAD_NUL as a projection of the library invariant"), carried to the FREE
     librep (           , R7: no header map HA). ZtInvU (DU/ZtInvU.v, image-free) is imported, not copied (r1 of this file,
             , copied hdr_nul / DEF_GZHEAD_NUL with suffix _r2; set aside in sites/attic/).
   Use as a Section Hypothesis named  LR_GZNUL_r2 : LR_GZNUL_r2_stmt librep. STATEMENT ONLY. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
Open Scope Z_scope.

#[local] Abbreviation DSt := (DState.dstate bptr DslZlib.zt DslZlib.zobj).

(** LR_GZNUL_r2: the free representation projects to ZtInvU.DEF_GZHEAD_NUL (11-15 GZNUL over librepPx, HA dropped) *)
Definition LR_GZNUL_r2_stmt (librep : (word -> option byte) -> DSt -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m d ps LA LBL, librep m d ps LA LBL -> ZtInvU.DEF_GZHEAD_NUL d.
