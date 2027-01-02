(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*           (                 2 (a);                 dsl_cstr does not round its block up, so a header string's NUL
   can be its block's last byte): the ASan heap's tail law. A heap block's bytes from its end to the next 8-byte
   boundary are mapped, readable and in the footprint. ASan maps whole 8-byte granules, and that tail is the start of
   the chunk's right redzone, inside its slot (primary: the user size is rounded up to 8 inside the slot) or inside
   its mapping (secondary: page-rounded). musl's strlen reads the aligned word that holds a string's NUL (       's
   GBSLA, ZdGuardStmtA.gb_slackA). U's twin is RHeapTailU.RHEAP_rd_upto8 at the block's end.
   Stated BESIDE AMalloc_iface, not as a field of AMallocIface: no consumer of AMalloc_iface rebuilds and the instance
   record is unchanged. The instance proves it as a theorem (mmap-port, after W5s,          ); a consumer takes it as a
   Section hypothesis until then. Statement only. NEW.
   r1 (       , DRAFT for           / mmap-port): the footprint range runs from the block's start to the tail's end,
   rng RNG A (n + tail) (was rng RNG (A + n) tail). musl's strlen reads the aligned word that holds a string's NUL, and
   that word can straddle the block's end; gb_slackA asks one range from the buffer to the slack's end, which two ranges
   (the block's, AI_block, and the tail's) do not give. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMalloc_iface.
Open Scope Z_scope.

Section AMallocTail.
  Context {rc : runConstT}.

  (** the tail law: for a heap block [A, A + n) of AHEAP, the bytes up to the next multiple of 8 *)
  Definition ablock_tail8 (AI : AMallocIface) : Prop :=
    forall L RNG st LB m p A n,
      AHEAP AI L RNG st LB m -> In (HB p A n) LB ->
      exists bs : list byte, bytes_at asegs m (A + n) bs /\ Z.of_nat (length bs) = (- (A + n)) mod 8
                             /\ rng RNG A (n + Z.of_nat (length bs)).
End AMallocTail.
