(*                           (                      ,           's direction of       ; api r2          ASAN, pin
               (sha256 f60a4cf2 of the stripped twin), lps         ):                             = the ONE copy of the VM
   check arms' compare sites after a want/got note. Raw walks, symbol plus offset only, the 11-15 names AND the 11-15
   statement form (                   , replay 0): over r2 A_tr_J.lregs0 (             's twin: V in s10, the shadow base
   in s6), ending at A_tr_J.A_TR_JOIN0 (target_run+0x56cc) or the fail tail A_S06_VOP_wH.A_TR_VF (target_run+0x4d40,
                's twin of 11-15 A_tr_V0A), so the relabelled 11-15 arm proofs apply them as they are.
   - A_TR_VCMP1 = target_run+0x47a8: after the digest arm's want/got line (11-15 A_tr_V1A.A_TR_VCMP1, +0x4a50 there):
     `bne s3,s2 -> the fail tail ; j the join` (r2 code: the digest arm's note block +0x4798 .. +0x47a4);
   - A_TR_VCMP2 = target_run+0x490c: after the last arm's line (11-15 A_tr_V1A.A_TR_VCMP2, +0x4b74): `bne s2,s3 ..`;
   - A_TR_VCMP3 = target_run+0x4bb8: after the count / live arms' shared note block +0x4ba8 (11-15 A_tr_V2A.A_TR_VCMP3,
     +0x4e20): `bne s2,s3 ..`.
   Lemmas: A_tr_VCMP (11-15 A_tr_V1A.A_tr_VCMP, l.97: the two sites VCMP1 / VCMP2 in one lemma over s2's and s3's
   values), A_tr_VCMP3 (11-15 A_tr_V2A.A_tr_VCMP3, l.222).
   v2 (      ): v1 (        , placed in       l0za) also defined A_TR_VUJ and A_tr_VUj, which              's
   D17b/DUA/Tr2/Pf/A_S06_VOP_wH already holds (the one copy,    ): removed here; v1's statements over ASpInv.lregsA are
   restated over A_tr_J.lregs0 (lregsA F SPE .. = lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) .. by unfolding). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH.   (* A_TR_VF *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_VCMP1 : Z := AddrA.f_target_run + 0x47a8.  (** after the digest arm's want/got line: bne s3,s2 *)
Definition A_TR_VCMP2 : Z := AddrA.f_target_run + 0x490c.  (** after the last arm's want/got line: bne s2,s3 *)
Definition A_TR_VCMP3 : Z := AddrA.f_target_run + 0x4bb8.  (** after the count / live arms' want/got line: bne s2,s3 *)

Section TrVCMP.
  Context {rc : runConstT}.

  (** a compare site after a want/got line (+0x47a8: bne s3,s2 ; +0x490c: bne s2,s3): the two values differ -> the fail
      tail; else j the join. [p] is s2's value, [q] s3's *)
  Lemma A_tr_VCMP : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB p q cmp : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    (cmp = A_TR_VCMP1 \/ cmp = A_TR_VCMP2) -> 0 <= p < 2^64 -> 0 <= q < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if p =? q then A_TR_JOIN0 else A_TR_VF)) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 cmp) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros EC PR QR K. unfold lregs0 in *.
    destruct EC as [-> | ->]; [unfold A_TR_VCMP1| unfold A_TR_VCMP2]; zstep;
      (destruct (Z.eqb_spec p q) as [E|N];
       [ brF_f Br; clear Br; zstep; try (replace (p =? q) with true in K by (symmetry; apply Z.eqb_eq; exact E));
         unfold A_TR_JOIN0 in K; exact K
       | brF_t Br; clear Br; try (replace (p =? q) with false in K by (symmetry; apply Z.eqb_neq; exact N));
         unfold A_TR_VF in K; exact K ]).
  Qed.

  (** the compare site after the count / live arms' want/got line (+0x4bb8: bne s2,s3 -> the fail tail ; j the join).
      [p] is s2's value, [q] s3's *)
  Lemma A_tr_VCMP3 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB p q : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    0 <= p < 2^64 -> 0 <= q < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if p =? q then A_TR_JOIN0 else A_TR_VF)) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VCMP3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR QR K. unfold lregs0 in *.
    unfold A_TR_VCMP3; zstep;
      (destruct (Z.eqb_spec p q) as [E|N];
       [ brF_f Br; clear Br; zstep; try (replace (p =? q) with true in K by (symmetry; apply Z.eqb_eq; exact E));
         unfold A_TR_JOIN0 in K; exact K
       | brF_t Br; clear Br; try (replace (p =? q) with false in K by (symmetry; apply Z.eqb_neq; exact N));
         unfold A_TR_VF in K; exact K ]).
  Qed.
End TrVCMP.
