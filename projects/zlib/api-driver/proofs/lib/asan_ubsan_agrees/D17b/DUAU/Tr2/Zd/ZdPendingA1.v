(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 1,          ;            's              ): retarget_r5 FIXED the 11-15 image
   range in apdA_fp (the 11-15 bounds as literals) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Nothing else
   changed. Comment reworded        (no literal addresses in my notes), text otherwise as           *)
(* BOTH-image text Both/DUA/Zd/ZdPendingA1.v (b5 (                ), seat of             ,           ), handed in in
                        NOT BUILT when handed in. How it was made, in the words of its draft header:
   b5 DRAFT, UNBUILT: the NON-WALK part of the both twin of                      under the split by name (made by                  ); the walk is in ZdPendingA1W.v *)
(* reloc14 2beb30e84090b58df901d9e6fd2c9cce *)
(*              (ASan deflate, deflatePending's whole call, part 1): the walk of deflatePending on the set-16 dsl ASan
   image (       , partd/dis/a_deflatePending.s) in the footprint form, on a legal stream with both out-pointers not
   NULL (ZdSetHeaderA1's recipe): the 16-byte frame, deflateStateCheck inline, *pending := state->pending (the low 32
   bits) and *bits := state->bi_valid, each store after ASan's 4-byte check of its target (the shadow byte r of the
   target's granule: r = 0, or the slow path's (p & 7) + 3 < r), then Z_OK. U: ZdRawU.deflatePending_raw. *)
(* zlib 1.4 (                 ): the state is 5968 bytes; *bits is stored before *pending; *pending is stored
   through a 32-bit fit test, so the walk takes `0 <= pend < 2 ^ 32` (s2's ZdRawU.deflatePending_raw). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.   (* rt_cellsA_munch, sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DPD : Z := AddrAU.f_deflatePending.   (**         *)

(** where things lie: the 16-byte frame on the thread stack in HighMem; the z_stream pv, the state S and the two u32
    targets pc / bc (application memory) apart from it and from each other *)
Definition apdA_geo (sp lo pv S pc bc : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrAU.img_hi <= S /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= lo
  /\ AddrAU.img_hi <= pc /\ pc mod 4 = 0 /\ amem_rng pc 4 /\ (pc + 4 <= sp - 16 \/ sp <= pc)
  /\ (pc + 4 <= pv \/ pv + 112 <= pc) /\ (pc + 4 <= S \/ S + 5968 <= pc)
  /\ AddrAU.img_hi <= bc /\ bc mod 4 = 0 /\ amem_rng bc 4 /\ (bc + 4 <= sp - 16 \/ sp <= bc)
  /\ (bc + 4 <= pv \/ pv + 112 <= bc) /\ (bc + 4 <= S \/ S + 5968 <= bc) /\ (pc + 4 <= bc \/ bc + 4 <= pc).

(** the footprint: the image, the frame, the z_stream, the state, the two targets, with their shadow *)
Definition apdA_fp (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp pv S pc bc : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pc 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pc) 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG bc 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of bc) 1.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Lemma land7A : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(** ASan's slow-path test for a u32 at a granule's start whose shadow byte is r: 3 < r, signed *)
Lemma blt3A : forall r, 4 <= r <= 7 -> bv_lts (Z_to_bv 64 (0 + 3)) (Z_to_bv 64 r) = true.
Proof.
  intros r H. assert (HR : r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  destruct HR as [->|[->|[->| ->]]]; vm_compute; reflexivity.
Qed.

(** the shadow of a u32 target (4-aligned): one byte, zero or a partial granule's count above the word *)
Lemma shz4_byteA : forall (m : mem) P, P mod 4 = 0 -> 0 <= P -> shz psegs m P 4 ->
  exists r, (r = 0 \/ (P mod 8 = 0 /\ 4 <= r <= 7)) /\ u8ro psegs m (shadow_of P) [Z_to_bv 8 r].
Proof.
  intros m P P4 P0 (r & LAST & U).
  assert (N1 : nshz P 4 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  unfold shz_bytes in U. rewrite N1 in U. cbn [Nat.pred repeat app] in U.
  exists r. split; [| exact U]. unfold shz_last_ok in LAST. Z.div_mod_to_equations. lia.
Qed.