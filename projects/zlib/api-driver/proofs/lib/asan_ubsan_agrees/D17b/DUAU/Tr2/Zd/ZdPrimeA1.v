(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 1,          ;            's              ): retarget_r5 FIXED the 11-15 image
   range in aprA_fp (the 11-15 bounds as literals) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Nothing else
   changed. Comment reworded        (no literal addresses in my notes), text otherwise as           *)
(* BOTH-image text Both/DUA/Zd/ZdPrimeA1.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the NON-WALK part of the both twin of                    under the split by name (                 ; the walk is in ZdPrimeA1W.v), NOT built, NOT a delivery. AT THE BOTH IMAGE (rules                        ; both listing l.98802-     ): the frame is 128 bytes with 24 spare bytes under s11 ([aprA_frame], [aprA_geo], [aprA_fp]); the return address of the call of _tr_flush_bits is + 0x374. The lemmas keep their statements. The comment below is the ASan template's: ITS OFFSETS AND ITS 112-BYTE FRAME ARE THE ASan IMAGE's. *)
(* reloc14 6c51b5896a6ca31f831e7e63be1911de *)
(*              (ASan deflate, deflatePrime's whole call, part 1,           ): the walks of deflatePrime on the dsl ASan
   image in the footprint form, on a legal stream (ZdGetDictA1's recipe).
   zlib 1.4 (                 ; REWRITTEN from the 1.4 image, s3/dis/a14.dis at f_deflatePrime        , 984 bytes;
   1.3.1's was 688): 1.4's deflatePrime first moves the pending bytes to the start of pending_buf (an INLINE byte
   loop, each load and each store behind ASan's shadow check) and sets pending_out := pending_buf, and its room check
   is pending_buf_size - pending < (bi_valid + bits) >> 3. The pieces, by offset:
     [apr_headA]  + 0x000 .. + 0x110: the 112-byte frame, deflateStateCheck inline, the bits check (unsigned
                  16 < bits: Z_BUF_ERROR through the epilogue), else on at + 0x110;
     [apr_ptrsA]  + 0x110: pending_out and pending_buf read; equal: on at + 0x1f8; else pending read: 0: on at
                  + 0x1e0; else the move loop's head + 0x16c;
     [apr_mvA]    + 0x16c: ONE round of the move loop (a byte from src to dst), to the head again or to + 0x1e0;
     [apr_poA]    + 0x1e0: pending_out := pending_buf, on at + 0x1f8;
     [apr_roomA]  + 0x1f8: the room check (Z_BUF_ERROR through the epilogue), else the bit loop's set-up to its
                  head + 0x2b4;
     [apr_iterA]  + 0x2b4: one trip of the bit loop to the call of _tr_flush_bits (put = min(16 - bi_valid, bits));
     [apr_back_moreA] / [apr_back_doneA]  + 0x308: back from the call, to the head again or to the epilogue;
     [apr_epiA]   + 0x258: the epilogue.
   The arithmetic lemmas are ZdPrimeKitA's (copies of U's ZdPrimeRawU's). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPendingA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdPrimeKitA.   (* the arithmetic, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.   (* wrap16 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit3A.   (*         general lemmas, copies of A_updwinF's *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DPR : Z := AddrAU.f_deflatePrime.
(** the return address of the call of _tr_flush_bits *)
Definition A_DPR_RA : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePrime + 0x374.

(** BOTH image: the frame at sp - 128: 24 spare bytes, then s11 .. s0 and ra (the ASan frame: sp - 112, 8 spare bytes) *)
Definition aprA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 128)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 j; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

(** where things lie: the 128-byte frame on the thread stack in HighMem; the z_stream pv and the state S (application
    memory) apart from it and from each other *)
Definition aprA_geo (sp lo pv S : Z) : Prop :=
  lo + 128 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 128
  /\ 0 < pv /\ pv mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state with their shadow *)
Definition aprA_fp (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp pv S : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 128) 128 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746.

(** the bits check, bltu 16, bits: unsigned, so a negative bits fails it too *)
Lemma ltu16A : forall bits, -2 ^ 63 <= bits < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits) = true <-> (bits < 0 \/ 16 < bits).
Proof.
  intros bits H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  change (16 mod 2 ^ 64) with 16. Z.div_mod_to_equations. lia.
Qed.

Lemma ltu_litA : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

(** the bi_buf store (lh ; sllw ; or ; sh) in this image's form: its low 16 bits are the model's
    [bi_buf | wrap16 (bits << bi_valid)] (ZdPrimeKitA.dp_bb_store with the mask's 64-bit and dropped) *)
Lemma dp_bb_storeA : forall bb bv put value, 0 <= bb < 2 ^ 16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (Z.land (bv_swrap 32 (Z.land value (2 ^ put - 1) ≪ (bv mod 32))) 18446744073709551615)))
  = le2 (Z_to_bv 64 (Z.lor bb (ZIface.wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp.
  rewrite <- (ZdPrimeKitA.dp_bb_store bb bv put value Hb Hv Hp).
  pose proof (ZdPrimeKitA.dp_mask_range put value ltac:(lia)) as MR.
  assert (P16 : 2 ^ put <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  replace (Z.land (Z.land value (2 ^ put - 1)) 18446744073709551615) with (Z.land value (2 ^ put - 1)); [reflexivity|].
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones (Z.land value (2 ^ put - 1)) 64) by lia.
  symmetry. apply Z.mod_small. lia.
Qed.

(** the same two facts in the form the stepper leaves at zlib 1.4's walk: `x mod 2^64` where the 1.3.1 walk had
    `Z.land x (2^64 - 1)` *)
Lemma dp_maskM : forall put value, 0 <= put <= 16 ->
  Z.land (value mod 18446744073709551616)
    (Z.lxor (bv_swrap 32 (18446744073709551615 ≪ (put mod 32)) mod 18446744073709551616) 18446744073709551615)
  = Z.land value (2 ^ put - 1).
Proof.
  intros put value Hp. rewrite <- (ZdPrimeKitA.dp_mask put value Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- !(Z.land_ones _ 64) by lia. reflexivity.
Qed.

Lemma dp_bb_storeM : forall bb bv put value, 0 <= bb < 2 ^ 16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (bv_swrap 32 (Z.land value (2 ^ put - 1) ≪ (bv mod 32)) mod 18446744073709551616)))
  = le2 (Z_to_bv 64 (Z.lor bb (ZIface.wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp. rewrite <- (dp_bb_storeA bb bv put value Hb Hv Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- (Z.land_ones _ 64) by lia. reflexivity.
Qed.

Lemma dp_srawM : forall value put, -2 ^ 31 <= value < 2 ^ 31 -> 0 <= put <= 16 ->
  bv_swrap 32 (bv_swrap 32 (value mod 18446744073709551616) ≫ (put mod 32)) = Z.shiftr value put.
Proof.
  intros value put Hv Hp. rewrite <- (ZdPrimeKitA.dp_sraw value put Hv Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- (Z.land_ones _ 64) by lia. reflexivity.
Qed.

(** a u16 cell's value only matters through its two bytes *)
Lemma rw_C2_le2A : forall (m : mem) a w1 w2, rw_cells psegs m a [C2 w1] -> le2 w1 = le2 w2 -> rw_cells psegs m a [C2 w2].
Proof.
  intros m a w1 w2 ((WF & B) & W) E. split; [split|].
  - first [exact WF | cbn in *; tauto].
  - cbn [cells_bytes cbytes] in *. rewrite <- E. exact B.
  - exact W.
Qed.

(** sraiw by 3 of an int (the room check's (bi_valid + bits) >> 3), in the form the stepper leaves *)
Lemma sraiw3A : forall v, -2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (bv_swrap 32 v ≫ 3) = Z.shiftr v 3.
Proof.
  intros v Hv. rewrite (ZdPrimeKitA.swrap_id32 v Hv). apply ZdPrimeKitA.swrap_id32.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(* a one-byte zero shadow at B: its read at wa B (and at wa (B + 0)) *)
Local Ltac sh_rd0 H :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) 1) =>
    let RD := fresh "RD" in let RD' := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (wa B) H eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD;
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (wa (B + 0)) H eq_refl ltac:(lia)
                  eq_refl) as RD'
  end.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(* a build-time look at the machine state (the log line starts DPRDBG) *)
Local Ltac showst tag := lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac "DPRDBG" tag pc R end.

(** the shadow byte's address of S + off, any off inside the struct, as the off / 8 -th byte after S's *)
Lemma sh_offA : forall S SVS off k, 0 < S -> S mod 8 = 0 -> SVS = Z.shiftr S 3 + 2147450880 -> 0 <= off ->
  k = off / 8 -> Z.shiftr (S + off) 3 + 2147450880 = SVS + k.
Proof.
  intros S SVS off k S0 S8 E O K. subst SVS k. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.