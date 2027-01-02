(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_di2F.v (template md5         ) against the laid both
   Both/DUA/Zd/A_diStmt (711ab3a7, b5's form), on the both deflateInit2_ after the state's zalloc (both listing
   l.95532-     , the epilogue l.95821-     ). What the both code does differently: the windowBits fix-up is already
   done at the entry (s7 holds w9), so adiA_sS starts with the call's arguments; `__asan_memset(S, 0, 5968)` clears the
   WHOLE grant (a2 = s3); the set-up stores check strm->state's alignment (`and a4,s2,7 ; bnez a4`) and compute S + 8
   in a5 and its shadow in a6; the spills go to slots 8 (the shadow of S + 8), 16 (S + 8) and 32 (S + 132); the
   shadows of pv + 64 / pv + 80 are read through s8 / s5. adi_sS2 is RE-STATED (whole paths): its frame slots and
   registers are the both code's. The whole grant is zero after the memset, so the set-up runs over the pieces of the
   zero body, and the result is put back over A_diStmt.adi_zbody (no cell of adi_s1 reads the grant's first 8 bytes).
   The lemmas keep the template's names; the step comments are the both code's. *)
(*              (ASan deflate): the walks of DUA/Zd/A_diStmt's deflateInit2_ pieces after the state's zalloc: adiA_s0
   (NULL: Z_MEM_ERROR) and adiA_sS (the state's set-up, on to the window's zalloc).
   zlib 1.4 (                 ): adiA_sS is three steps: the w_bits fix-up and the call's arguments (+ 0x1c0 ..
   + 0x1ec), __asan_memset(S + 8, 0, 5960) through A_dkitF.amsR, and the set-up stores (adi_sS2, + 0x1f0 .. + 0x358)
   over the zeroed grant as the struct's pieces (A_dikitF.adi_zpieces), so each store replaces one piece. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.   (* speed (         ): rw_cells_app, the state's split / join *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
(* speed (    ;          , the devices of the placed ASan r2                         , word for word at the AU names):
   the state's big payload offsets / sizes as constants (convertible to the literals) *)
#[local] Definition o5888 : nat := 5888.
#[local] Definition n2804 : nat := 2804.
#[local] Definition n2880 : nat := 2880.
(* a store's mem_after_store runs cbn on the unary cell sizes of the fact it writes and of every fact it moves; the
   state's blobs (CB 2804 + CB 2880) cost 13-16 s per store (this text's port: 14 sentences of 13-16 s, 211 s). The walk
   keeps the state in three parts (S .. S + 204, the blobs S + 204 .. S + 5888 that no step touches, hidden,
   S + 5888 .. S + 5968), carries the blobs once to the current memory over a munch / wmono pair, and joins the parts.
   The split is a change to (c1 ++ c2): the kernel checks it by computing app. *)
Local Ltac st_split H k H1 H2 :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?cs =>
    let c1 := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let c2 := eval cbv beta iota delta [skipn] in (skipn k cs) in
    change (rw_cells sg mm A (c1 ++ c2)) in H;
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2)) in H;
    destruct H as [H1 H2]
  end.
Local Ltac rebase H v :=
  lazymatch type of H with rw_cells _ _ ?A _ =>
    replace A with v in H by (rewrite <- ?Z.add_assoc; f_equal; reflexivity)
  end.
Local Ltac st_join H1 H2 H :=
  lazymatch type of H1 with rw_cells ?sg ?mm ?A ?c1 =>
  lazymatch type of H2 with rw_cells _ _ ?A2 ?c2 =>
    replace A2 with (A + Z.of_nat (cells_size c1)) in H2 by (rewrite <- ?Z.add_assoc; f_equal; reflexivity);
    pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2) (conj H1 H2))
      as H;
    clear H1 H2
  end end.
Local Ltac hide H := let T := type of H in change (id T) in H.
(* a hidden fact H (about the walk's first memory) carried to the current memory over MU / WM; n = its size *)
Local Ltac recarry H n MU WM :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of H with id (rw_cells _ ?m0 ?A ?cs) =>
  lazymatch type of MU with munch ?W _ _ =>
    let D := fresh "D" in
    assert (D : disjoint_from W A (Z.of_nat (cells_size cs)))
      by (change (Z.of_nat (cells_size cs)) with n; cbn [disjoint_from]; repeat split; try exact I; lia);
    let H' := fresh "R" in
    pose proof (rw_cells_transport psegs W m0 mm A cs H MU WM D) as H';
    clear H D; rename H' into H
  end end end.
(* the parts' payload literals kept small during the walk: every store's `rewrite .. in *`, `remember` and transport
   walk them; the cells are changed to forms convertible to the statement's *)
Local Ltac shrink_parts SB2 SB3 :=
  lazymatch type of SB3 with context [sl ?b _ _] =>
    try change (sl b 5888 8) with (sl b o5888 8) in SB3;
    try change (sl b 5896 4) with (sl b (o5888 + 8) 4) in SB3;
    try change (sl b 5900 4) with (sl b (o5888 + 12) 4) in SB3;
    try change (sl b 5904 4) with (sl b (o5888 + 16) 4) in SB3;
    try change (sl b 5908 44) with (sl b (o5888 + 20) 44) in SB3;
    try change (sl b 5952 8) with (sl b (o5888 + 64) 8) in SB3;
    try change (sl b 5960 8) with (sl b (o5888 + 72) 8) in SB3;
    try change (CB 2804 (sl b 204 2804)) with (CB n2804 (sl b 204 n2804)) in SB2;
    try change (CB 2880 (sl b 3008 2880)) with (CB n2880 (sl b (204 + n2804) n2880)) in SB2
  end.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_s0_ok : adiA_s0.
Proof.
  unfold adiA_s0.
  intros RNG F fc sp lo pv Q m j0 j8 j16 j24 j32 v40 v48 v56 v64 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_DI_RA_S, adiA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x1d4: mv s2,a0 ; li a0,-4 ; beqz s2 (taken, -> + 0x658) *)
  zstep. zstep. zstep. if_true.
  (* + 0x658: the 13 restores ; add sp,176 ; ret *)
  do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end.
  apply K; exact ST.
Qed.

(** BOTH image, + 0x1f0 (back from __asan_memset(S, 0, 5968)) to the window's zalloc: strm->state (its alignment
    checked), s->strm and the set-up stores over the grant's pieces [adi_pieces0 zb]; the spills to slots 8 (the shadow
    of S + 8), 16 (S + 8) and 32 (S + 132); s6 = S + 80, s7 / s9 the shadow of S + 132 / S + 80, a5 = S + 8,
    a6 = S + 132 (ASan, zlib 1.4: slots 0 / 16 / 24, the shadows of pv + 64 / pv + 80 in s3 / s8) *)
  (** speed (    ;          , as the placed ASan r2 twin's adi_sS2_tail): the tail of adi_sS2 from the w_mask store on
      as its own lemma, so neither Qed is over 2 s (the port's one Qed: 2.01 s). Its statement is the proof state there
      (printed by a dev-only       build, written out by          's                  ; the footprint facts RIMG RSTK RPV
      RPVS RS RSS put back by hand, the shadow bounds as the text's own numerals); its proof is the original tactics *)
  Lemma adi_sS2_tail :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (st zah zfh opq wr w9 ml strat lv : Z),
    forall (zb j0 j8 j16 j24 j32 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y17 y28 y29 y30 y31 : word),
    forall (LO : lo + 176 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 176),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : pv + 112 <= lo ∨ sp <= pv),
    forall (PI : AddrAU.img_hi <= pv),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 176) 176),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 5968 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 5968 <= 2 ^ 47),
    forall (SA : S + 5968 <= lo ∨ sp <= S),
    forall (PS : pv + 112 <= S ∨ S + 5968 <= pv),
    forall (SI : AddrAU.img_hi <= S),
    forall (RS : rng RNG S 5968),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 746),
    forall (m0 m1 m2 m3 m4 m5 : mem),
    forall (ST : stk psegs m5 lo (sp - 176)),
    forall (MI : mem_inv psegs m5),
    forall (FR : rw_cells psegs m5 (sp - 176) [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 (Z_to_bv 64 strat); C8 (Z_to_bv 64 lv); C8 (Z_to_bv 64 ml); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (SZP : u8ro psegs m5 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SB2 : id (rw_cells psegs m (S + 204) [CB n2804 (sl zb 204 n2804); CB n2880 (sl zb (204 + n2804) n2880)])),
    forall (SB3 : rw_cells psegs m5 (S + 5888) [CB 8 (sl zb o5888 8); CB 4 (sl zb (o5888 + 8) 4); CB 4 (sl zb (o5888 + 12) 4); CB 4 (sl zb (o5888 + 16) 4); CB 44 (sl zb (o5888 + 20) 44); CB 8 (sl zb (o5888 + 64) 8); CB 8 (sl zb (o5888 + 72) 8)]),
    forall (SZS : u8ro psegs m5 SVS (repeat (Z_to_bv 8 0) 746)),
    forall (STR : 0 <= st < 2 ^ 64),
    forall (ZA : 0 < zah < 2 ^ 64),
    forall (ZA2 : zah mod 2 = 0),
    forall (ZO : 0 <= opq < 2 ^ 64),
    forall (WRR : 0 <= wr <= 2),
    forall (VR : 9 <= w9 <= 15),
    forall (MLR : 1 <= ml <= 9),
    forall (K : ∀ (m' : mem) (a4 : word), munch [(sp - 176, sp); (pv + 56, pv + 64); (S, S + DI_SIZE)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 176) → adiA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (shadow_of (S + 8)))) (C8 (Z_to_bv 64 (S + 8))) (CB 8 j24) (C8 (Z_to_bv 64 (S + 132))) (C8 (Z_to_bv 64 strat)) (C8 (Z_to_bv 64 lv)) (C8 (Z_to_bv 64 ml)) (C8 (Z_to_bv 64 pv)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 → rw_cells psegs m' (pv + 48) (adi_strm 0 S zah zfh opq) → shz0 psegs m' pv 112 → rw_cells psegs m' S (adi_s1 zb pv wr w9 ml) → shz0 psegs m' S DI_SIZE → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_DI_RA_W) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (1 ≪ w9)) (Z_to_bv 64 2) (Z_to_bv 64 zah) a4 (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (S + 132)) y17 (Z_to_bv 64 S) (Z_to_bv 64 DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 (shadow_of (S + 132))) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (shadow_of (S + 80))) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 48))) y28 y29 y30 y31) F (Z_to_bv 64 zah) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 5968 <= 2 ^ 47),
    forall (S7 : Z.land S 7 = 0),
    forall (SPB : 2147450880 <= SVP ∧ SVP + 14 <= 17594333495296),
    forall (SSB : 2147450880 <= SVS ∧ SVS + 746 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (MU : munch [(sp - 176, sp); (pv + 56, pv + 64); (S, S + 5968)] m m5),
    forall (WM : wmono psegs m m5),
    forall (MU2 : munch [(sp - 176, sp); (pv + 56, pv + 64); (S, S + 204); (S + 5888, S + 5968)] m m5),
    forall (RD : ov_read_bytes psegs m (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (ZS : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m1 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m2 (wa (SVS + 6)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m3 (wa (SVS + 10)) 1 = Some [Z_to_bv 8 0]),
    forall (RD4 : ov_read_bytes psegs m4 (wa (SVS + 10)) 1 = Some [Z_to_bv 8 0]),
    forall (SB1 : rw_cells psegs m5 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 42); CB 4 (sl zb 12 4); CB 8 (sl zb 16 8); CB 8 (sl zb 24 8); CB 16 (sl zb 32 16); C4 (Z_to_bv 64 wr); CB 4 (sl zb 52 4); C8 (Z_to_bv 64 0); CB 8 (sl zb 64 8); CB 1 (sl zb 72 1); CB 7 (sl zb 73 7); C4 (Z_to_bv 64 (1 ≪ w9)); C4 (Z_to_bv 64 w9); CB 4 (sl zb 88 4); CB 4 (sl zb 92 4); CB 8 (sl zb 96 8); CB 8 (sl zb 104 8); CB 8 (sl zb 112 8); CB 8 (sl zb 120 8); CB 4 (sl zb 128 4); CB 4 (sl zb 132 4); CB 4 (sl zb 136 4); CB 4 (sl zb 140 4); CB 4 (sl zb 144 4); CB 48 (sl zb 148 48); CB 4 (sl zb 196 4); CB 4 (sl zb 200 4)]),
    forall (RD5 : ov_read_bytes psegs m5 (wa (SVS + 11)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 (S + 8))) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 w9)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 5968)) TEmpty) (Some (Z_to_bv 64 (1 ≪ w9))) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 6))) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 (pv + 64))) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 10))) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 10))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 1))) TEmpty) (Some (Z_to_bv 64 (pv + 48))) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 8))) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (pv + 80))) TEmpty) (Some (Z_to_bv 64 ml)) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 176))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 (S + 88))) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 80))) TEmpty) (Some (Z_to_bv 64 (Z.land S 7))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x2b0)) fc None m5 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv S Q m st zah zfh opq wr w9 ml strat lv zb j0 j8 j16 j24 j32 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y17 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI LI RIMG RSTK RPV SVP RPVS S0 S8 SM SA PS SI RS SVS RSS m0 m1 m2 m3 m4 m5 ST MI FR SZP SB2 SB3 SZS STR ZA ZA2 ZO WRR VR MLR K LO0 PVR SR S7 SPB SSB HN14 HN744 ESVP ESVS MU WM MU2 RD ZS RD0 RD1 RD2 RD3 RD4 SB1 RD5.
  (* sd a6,8(sp) = shadow(S + 8) ; add a3,a1,-1 ; add a0,s2,136 ; sw a3 -> w_mask ; srl ; add ; lb shadow(S + 136) ;
     bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 136) 17. sh_rd SZS 17. zstep. sx0. zstep. if_false.
  (* sd a5,16(sp) = S + 8 ; add a0,a2,7 ; add a6,s2,132 ; sw a0 -> hash_bits ; srl s7 ; add s7 ; lb shadow(S + 132) ;
     bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS 16. zstep. sx0. zstep. if_false.
  (* li a3,128 ; add a0,s2,140 ; sllw a3,a3,a2 ; srl a4 ; sw a3 -> hash_size ; add a4 ; lb shadow(S + 140) ; bnez *)
  zstep. zstep. zstep. rewrite (sllw_128 _ MLR). zstep. zstep. zstep. sh_atx ESVS SVS S (S + 140) 17. sh_rd SZS 17.
  zstep. sx0. zstep. if_false.
  (* add a3,a3,-1 ; add a0,s2,144 ; sw a3 -> hash_mask ; srl ; add ; lb shadow(S + 144) ; bnez *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 144) 18. sh_rd SZS 18. zstep. sx0. zstep. if_false.
  (* add a2,a2,9 ; zext.b ; li a3,171 ; mul ; srl a2,a2,9 ; sw a2 -> hash_shift *)
  zstep. zstep. zstep. zstep. zstep. rewrite (hshift_val _ MLR). zstep.
  (* lbu a0,0(s8) = shadow(pv + 64) ; bnez ; sd a6,32(sp) = S + 132 ; lbu a0,0(s5) = shadow(pv + 80) ; bnez ;
     ld a3 = zalloc ; ld a0 = opaque ; li a2,2 ; jalr a3 *)
  sh_rd SZP 8. zstep. zstep. if_false. zstep. sh_rd SZP 10. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 48) 6.
  sh_back ESVS SVS S (S + 132) 16. sh_back ESVS SVS S (S + 80) 10.
  replace (SVS + 1) with (Z.shiftr (S + 8) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  unfold id in PVM.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia); change (Z.to_nat (5968 / 8)) with 746%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS)
  end.
  recarry SB2 5684 MU2 WM. st_join SB2 SB3 SB23. st_join SB1 SB23 SB.   (* the state whole again *)
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | exact ZS | exact SZP1 | exact SB | exact SZS1].
  Qed.

Lemma adi_sS2 : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (st zah zfh opq wr w9 ml strat lv : Z) (zb j0 j8 j16 j24 j32 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG sp pv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sgeo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sfp RNG S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 176) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j32)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 st zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dikitF.adi_pieces0 zb) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE ->
  0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
  0 <= wr <= 2 -> 9 <= w9 <= 15 -> 1 <= ml <= 9 ->
  (forall (m' : mem) (a4 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 176, sp); (pv + 56, pv + 64); (S, S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 176) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 8)))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 132))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 strat)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 lv))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ml)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv))
       x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 S zah zfh opq) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s1 zb pv wr w9 ml) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_W) (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48))
                (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 opq) (Z_to_bv 64 (Z.shiftl 1 w9)) (Z_to_bv 64 2)
                (Z_to_bv 64 zah) a4 (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (S + 132)) y17
                (Z_to_bv 64 S) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80)))
                (Z_to_bv 64 (S + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 132))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64)))
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 80))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
           F (Z_to_bv 64 zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 48)) (Z_to_bv 64 (pv + 64))
             (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
             (Z_to_bv 64 S) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.DI_SIZE) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 wr)
             (Z_to_bv 64 w9) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) y25 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x1f0)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m st zah zfh opq wr w9 ml strat lv zb j0 j8 j16 j24 j32
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
    GEO FP SGEO SFP ST MI FR ZS SZP SB SZS STR ZA ZA2 ZO WRR VR MLR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  (* speed: K stays folded (every store's `rewrite .. in *` and the Qed would carry its unfolded statement) *)
  unfold A_DI_RA_W, DI_SIZE, adiA_frame, adi_strm in SM, SA, PS, RS, FR, ZS, SB, SZS |- *.
  unfold adi_pieces0 in SB.
  st_split SB 28%nat SB1 SBr. st_split SBr 2%nat SB2 SB3. rebase SB2 (S + 204). rebase SB3 (S + 5888). shrink_parts SB2 SB3. hide SB2.   (* speed, see st_split *)
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* both: the fact the inserted alignment check of strm->state closes on (`S & 7`) *)
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.   (* K folded (speed) *)
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 48) 6.
  pose proof (munch_refl [(sp - 176, sp); (pv + 56, pv + 64); (S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* the blobs' own munch: MU's window covers the whole state *)
  pose proof (munch_refl [(sp - 176, sp); (pv + 56, pv + 64); (S, S + 204); (S + 5888, S + 5968)] m) as MU2.
  (* ld a3,64(sp) = pv ; add a0,a3,56 ; srl a1 ; add a1 ; lbu a1 = shadow(pv + 56) ; bnez *)
  zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  (* and a4,s2,7 ; sd s2 -> strm->state ; ld a2,56(sp) = ml ; bnez a4 (S is 8-aligned) *)
  zstep. zstep. zstep. zstep. brF_f KA. clear KA.
  hide PVM.   (* speed (    ): no later store's transport needs pv's placement (unhidden for the closing asserts) *)
  (* srl a0,s2,3 ; add ; lbu shadow(S) ; bnez *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false.
  (* mv a1,s7 = w_bits ; sd a3 -> s->strm ; add a5,s2,8 ; srl a0,a5,3 ; add a6,a0,s10 ; lb shadow(S + 8) ; bnez *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
  (* li a3,42 ; add a0,s2,48 ; sw a3 -> status ; srl ; add ; lb shadow(S + 48) ; bnez ; sw s6 -> wrap *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. sx0. zstep. if_false. zstep.
  (* add a0,s2,84 ; srl ; add ; lb shadow(S + 84) ; bnez ; sw a1 -> w_bits *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 84) 10. sh_rd SZS 10. zstep. sx0. zstep. if_false. zstep.
  (* add s6,s2,80 ; srl s9 ; add s9 ; lb shadow(S + 80) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. sx0. zstep. if_false.
  (* li a3,1 ; add a0,s2,88 ; sllw a1,a3,a1 ; srl a3,a0,3 ; sw a1 -> w_size ; add a3 ; lb shadow(S + 88) ; bnez *)
  zstep. zstep. zstep. rewrite (sllw_1 _ VR). zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11.
  zstep. sx0. zstep. if_false.
  exact (adi_sS2_tail RNG F fc sp lo pv S Q m st zah zfh opq wr w9 ml strat lv zb j0 j8 j16 j24 j32 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y17 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI LI RIMG RSTK RPV SVP RPVS S0 S8 SM SA PS SI RS SVS RSS m0 m1 m2 m3 m4 m5 ST MI FR SZP SB2 SB3 SZS STR ZA ZA2 ZO WRR VR MLR K LO0 PVR SR S7 SPB SSB HN14 HN744 ESVP ESVS MU WM MU2 RD ZS RD0 RD1 RD2 RD3 RD4 SB1 RD5).
Qed.

Theorem adiA_sS_ok : adiA_sS.
Proof.
  unfold adiA_sS.
  intros MSR RNG F fc sp lo pv S Q m st zah zfh opq wr w ml strat lv body j0 j8 j16 j24 j32
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31
    GEO FP SGEO SFP MGEO MFP ST MI RT SSTK FR ZS SZP SB BL SZS AWIN STR ZA ZA2 ZO WRR WR MLR K.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof SGEO as SGEO0. pose proof SFP as SFP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  destruct MGEO as (LOM & SPLM). destruct MFP as (RSTKW & RWIN).
  unfold A_DI_RA_S, DI_SIZE in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 5968) with 5968%nat in SB, BL.
  unfold HIGHMEM_LO in SPL, SPLM. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* the shadow ranges, as atoms *)
  pose proof (win_nshzG (sp - 176) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NS : Z.of_nat (nshz S 5968) = 746) by (rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NP : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 746 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 176 - 4096) /\ shadow_of (sp - 176 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WS : shadow_of S + 746 <= shadow_of (sp - 176 - 4096) \/ shadow_of (sp - 176 - 4096) + 512 <= shadow_of S).
  { pose proof (sh_apart_rng S 5968 (sp - 176 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SA LOM; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WP : shadow_of pv + 14 <= shadow_of (sp - 176 - 4096) \/ shadow_of (sp - 176 - 4096) + 512 <= shadow_of pv).
  { pose proof (sh_apart_rng pv 112 (sp - 176 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LOM; lia)) as D.
    rewrite NP in D. exact D. }
  (* both: the grant's slices from byte 8 on are the same in the zero body and in [adi_zbody body] *)
  assert (SL8 : forall (o n : nat), (8 <= o)%nat ->
            sl (adi_zbody (repeat (Z_to_bv 8 0) 5968)) o n = sl (adi_zbody body) o n).
  { intros o n Ho. unfold sl, adi_zbody. replace o with ((o - 8) + 8)%nat by lia. rewrite <- !skipn_skipn.
    rewrite !skipn_app.
    rewrite (@skipn_all2 _ 8 (firstn 8 (repeat (Z_to_bv 8 0) 5968)))
      by (first [apply firstn_le_length | rewrite length_firstn; lia]).
    rewrite (@skipn_all2 _ 8 (firstn 8 body)) by (first [apply firstn_le_length | rewrite length_firstn; lia]).
    rewrite !length_firstn, repeat_length, BL. reflexivity. }
  assert (E1 : adi_s1 (adi_zbody (repeat (Z_to_bv 8 0) 5968)) pv wr w ml = adi_s1 (adi_zbody body) pv wr w ml).
  { unfold adi_s1, adi_x. rewrite !SL8 by (apply Nat.leb_le; reflexivity). reflexivity. }
  unfold adiA_frame, adi_strm in FR, ZS.
  (* + 0x1d4: mv s2,a0 ; li a0,-4 ; beqz s2 (S <> 0) *)
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* mv a0,s2 ; li a1,0 ; mv a2,s3 = 5968 ; jal __asan_memset *)
  zstep. zstep. zstep. zstep.
  (* __asan_memset(S, 0, 5968): the whole grant *)
  pose proof (proj2 (stk_split psegs m lo (sp - 176 - 4096) (sp - 176) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 176 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  eapply (amsR MSR RNG Q _ F fc) with (spc := sp - 176) (D := S) (c := 0) (n := 5968) (junk := body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB
    | intros _; split; [exact (shz0_shz psegs m S 5968 ltac:(lia) ltac:(lia) SZS) | exact AWIN]
    | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SSTK | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; clear - SA LOM; lia
    | exact RIMG | exact RSTKW | exact RS | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  change (Z.to_nat 5968) with 5968%nat in DC.
  (* the zeroed grant as the struct's pieces *)
  pose proof (adi_grant_split m1 S (repeat (Z_to_bv 8 0) 5968) (repeat_length _ _) DC) as (G0 & G8).
  change (skipn 8 (repeat (Z_to_bv 8 0) 5968)) with (repeat (Z_to_bv 8 0) 5960) in G8.
  pose proof (adi_zpieces m1 S (repeat (Z_to_bv 8 0) 5968) (repeat_length _ _) G0 G8) as SBZ.
  trc FR MU1 WM1. trc ZS MU1 WM1.
  assert (SZP1 : shz0 psegs m1 pv 112) by (eapply shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegs m1 S 5968) by (eapply shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 176)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  eapply adi_sS2 with (zb := adi_zbody (repeat (Z_to_bv 8 0) 5968));
    [ exact GEO0 | exact FP0 | exact SGEO0 | exact SFP0 | exact ST1 | exact MI1 | exact FR | exact ZS | exact SZP1
    | exact SBZ | exact SZS1 | exact STR | exact ZA | exact ZA2 | exact ZO | exact WRR | exact WR | exact MLR | ].
  intros m2 a4 MU2 WM2 MI2 ST2 FR2 ZS2 SZP2 SB2 SZS2.
  unfold DI_SIZE in MU2. rewrite E1 in SB2.
  assert (MU : munch [(sp - 176 - 4096, sp); (shadow_of (sp - 176 - 4096), shadow_of (sp - 176)); (pv + 56, pv + 64);
                      (S, S + 5968)] m m2).
  { rewrite EW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia. }
  pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM.
  assert (RT2 : rt_cellsA m2)
    by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; rewrite EW; repeat constructor; cbn [fst]; lia).
  assert (SZ2 : stk_shz0 psegs m2 (sp - 176) 4096)
    by (unfold stk_shz0 in *; eapply shz0_transport; [exact SZ1| exact MU2| rewrite NW; disj]).
  eapply K; [exact MU | exact WM | exact MI2 | exact RT2 | exact ST2 | exact SZ2 | exact FR2 | exact ZS2 | exact SZP2
            | exact SB2 | exact SZS2].
Qed.

End Walk.
