(*                      (                       , helper of owner          ;                                   ):
   D17b/DUAU/Tr2/AsanW/F_aalloc2s.v =               of                           (TOOLS 2646537a; its output is byte-identical
   to r10's, r12's and r13's) of the DUA r2 text
   D17b/DUA/Tr2/AsanW/F_aalloc2s.v md5                                  (replay 0); names and statements kept; AU r2 pin 82286177.
   - REVIEW-SIZE (STOP-CHECK): `AddrAU.img_hi * k <= a` with 0 <= k <= 1 is an ADDRESS bound (iclr_int: the client
     range lies below img_lo or at / above img_hi), not a size: kept.
   - REVIEW-CODEBOUND (x2, one line): AddrAU.f_..Allocator..Allocate.. + 0x54c is a pc in the continuation's machine
     state (the comparison on that line is `0 < id`), a real code address: kept (the cold build steps it on AU).
   - REVIEW-HEX: runtime layout VALUES, not image addresses (the allocator magic 0xCC6E96B9CC6E96B9, the shadow
     offset 0x7fff8000, the shadow / high-memory bounds 0x10007fff8000, 0x7fffffffffff, 0x2008fff7000, as in the
     placed DUA text): kept.
   - REVIEW-DEC (r12): every decimal the scan flags is a SIZE or COUNT that only lies inside the image range by its
     value (1048576, 131072, 65536; 65537 = the primary size-class limit + 1 in needed_size bounds;       = the
     secondary map size floor): kept, as in the placed DUA text.
   - REVIEW-ASANSHAD (r13, STOP-CHECK; also           's AU-shadow range and          's                    ): the
     decimal            in a premise `.. <= shad a` is the SHADOW of the ASan pin's img_hi (img_hi / 8 + 0x7fff8000;
     the AU value is           ): `          ` -> `(addr! (AddrAU.img_hi / 8 + 0x7fff8000))`, the spelling
     F_alarge's own ablk_shad_int already uses (x1).
   - FrameShA is not ported (                 ): `Require FrameShA` -> `Require` the placed AU                ,
     FrameShA.shad_div -> ARepFrame.shad_div (the same statement and proof, its     AU home). Symbol + offset only. THE ASan r2 HEADER FOLLOWS. *)
(*                               (                     ,           's W8-mallocS bundle,                           ; api r2 ASan):
   D17b/DUA/Tr2/AsanW/F_aalloc2s.v =           's               +              of the 11-15         D17b/AsanW/F_aalloc2s.v (replay 0),
   names and statements kept (relabelled). r2 fixes (tools in                              ):
   - data-address sums wrapped in addr! (               the steppers match cell addresses as literals);
   - image words relabel left unmapped named by symbol + offset (          +                       .got slots as AddrAU.sec_got_lo + offset, the r2 .got being the 11-15 .got moved as a block; TLS and .rodata words);
   - Ltac patterns that held addr! made generic (            ; addr! is refused in patterns);
   - rng_aimg patterns written as rng _ AddrAU.img_lo _ (             );
   - decimal image addresses and 11-15 image bounds named (             + asan/w8/decimals-W8*.tsv);
   - shad_div taken from its     home FrameShA (             );
   - code-pc terms in tactics wrapped in addr! where the walk computes the pc as a literal (              );
   - speed (      ): multi-goal calls split per goal; the poison calls by call_sp_clr (the callee's target region cleared in the continuation before post_call); allocBC_sec's Qed split: its proof from the n mod 8 case split on is the new lemma allocBC_sec_tail over the context printed there (                   );
   Symbol plus offset only. *)
(* reloc14 f421da7fb26898c30f783ada4faf6b7c *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 SysStepF StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_ammap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_apoison0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import APoisonR_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc2g.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ zify_prune_relevant_nog; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ].
Local Ltac mem_after_store ::= mem_after_store_fast.
(* [comment removed for export] *)
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.   (* [comment removed for export] *)
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
(* [comment removed for export] *)
Local Ltac fp_find8s X tac := first [ lazymatch goal with |- Exists _ ((?lo', _) :: _) => let Y := leftmost lo' in constr_eq X Y end; apply Exists_cons_hd; cbn [fst snd]; split; tac
                                    | apply Exists_cons_tl; fp_find8s X tac ].
Local Ltac fp_piece8 :=
  first [ lazymatch goal with |- (_ <= ?lo)%Z \/ _ => let X := leftmost lo in right; first [ fp_find8s X ltac:(fp_cheap8) | fp_find8s X ltac:(lia) ] end
        | left; fp_cheap8 | right; fp_find8c | right; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply Forall_nil.
(* [comment removed for export] *)
Local Ltac transport_after_call segs m m' MU WM ::=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;   (* [comment removed for export] *)
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ (* [comment removed for export] *)
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAU.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrAU.img_lo + k * 18446744073709551616 /\ AddrAU.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
(* [comment removed for export] *)
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Lemma gaas_sec_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a SB ms needed idx : Z),
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 SB)] ->                         (* [comment removed for export] *)
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)] ->                       (* [comment removed for export] *)
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 needed); C8 (Z_to_bv 64 idx)] ->   (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= needed <= ms -> 8192 <= ms -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) ->
  rng_aimg RNG -> rng RNG a 32 ->
  evtF asegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) s1
                    (Z_to_bv 64 4096) (Z_to_bv 64 (needed + 4095)) (Z_to_bv 64 needed) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x46c)) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x3dc)) fc None m (seg_rom asegs)).
Proof.
  intros until idx. intros I32 I64 HDR AL LO HI ND MS SB0 SBH DJ RIMG RA. pose proof (ablk_lin _ _ LO) as (ALO & AZ0 & _ & _).   (* [comment removed for export] *)
  unfold AINSTANCE in *.
  pose proof HDR as HDR0. rw_split HDR0 2%nat HDRa HDRb. rw_split HDRb 1%nat HDRs HDRc. clear HDRa HDRc.
  replace (a + Z.of_nat (cells_size [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms)])) with (a + 16) in HDRs by (cbn; lia).
  lstep.                                                         (* [comment removed for export] *)
  step. if_cases K0; zify_cond K0.                               (* [comment removed for export] *)
  2: step; zstep; zstep; step; if_cases K1; zify_cond K1.        (* [comment removed for export] *)
  3: { exfalso. clear -K0 K1 DJ ND ALO HI AL MS; lia. }
  (* [comment removed for export] *)
  all: lstep.                                                    (* [comment removed for export] *)
  all: zstep; zstep.                                             (* [comment removed for export] *)
  all: step; if_cases K2; [zify_cond K2| clear K2].              (* [comment removed for export] *)
  1,3: exfalso; apply K2; change 4095 with (2^12 - 1); rewrite zb_land_mask_l by lia; change (2^12) with 4096; clear -AL; Z.div_mod_to_equations; lia.
  all: zstep; step; if_lit.                                      (* [comment removed for export] *)
  all: zstep.                                                    (* [comment removed for export] *)
  all: setreg 12 (Z_to_bv 64 a) ltac:(f_equal; lia).
  all: lstep.                                                    (* [comment removed for export] *)
  all: zstep; zstep; zstep.                                      (* [comment removed for export] *)
  all: setreg 8 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) ltac:(rewrite land_align4096 by lia; f_equal; clear -ND MS HI ALO; Z.div_mod_to_equations; lia).
  all: step.                                                     (* [comment removed for export] *)
  all: apply evtF_done; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wpiece_ok (iv : Z * Z) : Prop := AIMG_HI <= fst iv \/ (AddrAU.d__ZN11__sanitizerL10stackStoreE <= fst iv /\ snd iv <= AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer).

Lemma disjoint_img2 : forall W A n, Forall wpiece_ok W -> 0 <= n ->
  (A + n <= AddrAU.d__ZN11__sanitizerL10stackStoreE \/ (AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer <= A /\ A + n <= AIMG_HI)) -> disjoint_from W A n.
Proof.
  intros W A n HW Hn HA. unfold wpiece_ok, AIMG_HI in *. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH].
Qed.

Lemma poison_cells_frame2 : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' -> Forall wpiece_ok W -> poison_cells m'.
Proof.
  intros m m' W PC MU WM HW. unfold poison_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]).
Qed.

Lemma premap_cells_frame2 : forall m m' W,
  premap_cells m -> munch W m m' -> wmono asegs m m' -> Forall wpiece_ok W -> premap_cells m'.
Proof.
  intros m m' W PC MU WM HW. unfold premap_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    first [ apply premap_canary_any
          | (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]) ].
Qed.

Lemma arelro_frame2 : forall m m' W,
  (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) -> munch W m m' -> Forall wpiece_ok W ->
  forall i, ARELRO_LO <= i < ARELRO_HI -> m' (wa i) = None.
Proof.
  intros m m' W RR MU HW i Hi. rewrite <- (RR i Hi). pose proof (MU (wa i)) as E.
  unfold ARELRO_LO, ARELRO_HI in Hi. rewrite wa_unsigned in E by lia. apply E.
  eapply disjoint_outside with (a := i) (n := 1); [| lia]. apply disjoint_img2; [exact HW| lia| unfold AIMG_HI; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma land_lnot7_eq : forall n, 0 <= n -> Z.land n (Z.lnot 7) = n - n mod 8.
Proof.
  intros n Hn. rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

(*             (speed, r2): StepF's call_sp with one hypothesis H cleared in the CONTINUATION before post_call. H is the
   callee's own target region (the fact post_call would drop after a failing transport lia); the callee's side goals still
   see it. Same proof state after the sentence as call_sp. *)
Local Tactic Notation "callc" uconstr(SPEC) hyp(H) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ eapply SPEC | clear H; post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.
Local Tactic Notation "call_sp_clr" uconstr(SPEC) hyp(H) :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; callc SPEC H; unname_sp
  | |- evtF _ _ _ (MS (mkR _ (Z_to_bv 64 (bv_unsigned ?sp + ?k)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
      name_sp sp k; callc SPEC H; unname_sp
  | _ => callc SPEC H
  end.

Section WithDepot.
Variable DI : ADepotIface.
(* [comment removed for export] *)
Hypothesis PR : poison_remap_stmt.

(* [comment removed for export] *)
Notation allocBC_WS L sp a ms :=
  ([(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144);
    (shad a + 512, shad a + ms / 8);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).

Definition allocBC_postS (L : alayout) (RNG : footprint) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32)
    (n S t a ms lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6,
    let AB := a + 4096 in let UB := a + 6144 in
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 AB) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m' (seg_rom asegs)
    /\ fp_le RNG RNG'
    /\ munch (allocBC_WS L sp a ms) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -128)
    /\ 0 < id < 2^31
    /\ rw_cells asegs m' (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (hdr_b1_mid 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
       (* [comment removed for export] *)
    /\ fill_at m' (shad a + 512) 256 0xfa
    /\ rw_cells asegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells asegs m' (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))])
    /\ fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa
    /\ ADEPOT DI L m' /\ poison_cells m' /\ premap_cells m'.

(*             (speed,     ): allocBC_sec's proof from its n mod 8 case split on, as its own lemma over the
   context printed there (Qed split; the literal addresses written back as symbol + offset). *)
Lemma allocBC_sec_tail : forall
    (L : alayout)
    (RNG : footprint)
    (R : Type)
    (k : AM R)
    (Q : R -> footprint -> machine_state -> Prop)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32)
    (m : amem)
    (n S t a ms idx SB lo sz pc : Z)
    (tb : list word)
    (tr : list Z)
    (fr0 : list byte)
    (ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word)
    (m1 : amem)
    (CEIL : ATOP <= lo)
    (LO : lo <= bv_unsigned sp + -128 - 1024)
    (TP : tp = Z_to_bv 64 ATP)
    (N : 1 <= n <= 2 ^ 29 - 2 ^ 16)
    (PRIM : is_primary n = false)
    (HMS : ms = sec_map_size n)
    (AAL : a mod 4096 = 0)
    (ALO : ablk a (a + ms))
    (AHI : a + ms <= ATOP)
    (DJSB : boxed (a + ms <= SB \/ SB + 137438953472 <= a))
    (SB0 : 0 <= SB)
    (SBH : SB + 137438953472 <= ATOP)
    (DJT : boxed (a + ms <= t \/ t + 4096 <= a))
    (DJC : boxed (a + ms <= al_ctx L \/ al_ctx L + 65536 <= a))
    (DJN : boxed (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a))
    (DJS : boxed (a + ms <= al_store L \/ al_store L + 8388608 <= a))
    (x14 : amem)
    (x : Z)
    (x30 : amem)
    (FR : rw_cells asegs x30 (bv_unsigned sp + -128) [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0])
    (HDRP : rw_cells asegs x30 a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 idx)])
    (SHU : rw_cells asegs x30 (shad a + 768) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))])
    (SHP : n mod 8 <> 0 -> rw_cells asegs m (shad (a + 6144) + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)])
    (junkT : list byte)
    (SHT : rw_cells asegs x30 (shad a + 768 + granules n) [CB (Z.to_nat (ms / 8 - 768 - granules n)) junkT])
    (PCB : poison_cells x30)
    (PMC : boxed (premap_cells m))
    (RELRO : forall i : Z, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None)
    (PP : rw_cells asegs x30 (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x55)) [C1 (Z_to_bv 8 1)])
    (I32 : rw_cells asegs x30 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 SB)])
    (I64 : rw_cells asegs x30 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)])
    (CX0 : AddrAU.img_hi <= al_ctx L)
    (CX1 : al_ctx L + 4096 <= ATOP)
    (T0 : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t))
    (T1 : t + 4096 <= ATOP)
    (SHT0 : sclr t 4096)
    (SHC : sclr (al_ctx L) 65536)
    (SHN : sclr (al_nodes L) 1048576)
    (SHS : sclr (al_store L) 8388608)
    (SS : rw_cells asegs x30 S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)])
    (SZ : sz = 1 + Z.of_nat (length tr))
    (SZB : sz <= 255)
    (TB : u64arr asegs x30 (S + 16) tb)
    (LTB : length tb = 255%nat)
    (TRF : map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr)
    (TRU : In (pc :: tr) (al_U L))
    (SPS : bv_unsigned sp <= S)
    (S47 : S + 2056 <= 2 ^ 47)
    (DEP : ADEPOT DI L m)
    (N0 : AddrAU.img_hi <= al_nodes L)
    (N1 : al_nodes L + 1048576 <= ATOP)
    (R0 : AddrAU.img_hi <= al_store L)
    (R1 : al_store L + 8388608 <= ATOP)
    (RIMG : rng_aimg RNG)
    (RSTK : rng RNG lo (bv_unsigned sp - lo))
    (RS : rng RNG S 2056)
    (RNO : rng RNG (al_nodes L) 1048576)
    (RST : rng RNG (al_store L) 8388608)
    (RCTX : rng RNG (al_ctx L) 4096)
    (RT : rng RNG t 4096)
    (RA : rng RNG a ms)
    (RSA : rng RNG (shad a) (ms / 8))
    (KONT : forall (RNG' : footprint) (m' : amem) (id : Z) (rax t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' t3' t4' t5' t6' : word), allocBC_postS L RNG sp gp tp F fc n S t a ms lo m RNG' m' (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2' (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (a + 4096)) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (a + 6144)) (Z_to_bv 64 (a + 6128)) s6' (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (a + 6144 + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m' (seg_rom asegs)) -> 0 < id < 2 ^ 31 -> implS asegs RNG' (aembed ATOP k) (epostF Q) (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2' (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (a + 4096)) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (a + 6144)) (Z_to_bv 64 (a + 6128)) s6' (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (a + 6144 + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m' (seg_rom asegs)))
    (NB : 64512 < n)
    (RZ : rz_size n = 2048)
    (RSE : rounded_size n = (n + 7) / 8 * 8)
    (RSR : n <= rounded_size n <= n + 7)
    (RSM : rounded_size n mod 8 = 0)
    (NSE : needed_size n = rounded_size n + 4096)
    (MSE : ms = (needed_size n + 4095) / 4096 * 4096 + 4096)
    (MSR : needed_size n + 4096 <= ms <= needed_size n + 8191)
    (MSM : ms mod 4096 = 0)
    (MSB : 73728 <= ms <= 536821760)
    (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
    (ALO1 : AddrAU.img_hi <= a)
    (AZ0 : 0 <= a)
    (kA : Z)
    (ABND : 0 <= kA <= 1)
    (ABNDa : AddrAU.img_hi <= a)
    (ABNDb : 17594333495296 * kA <= a)
    (ABNDc : a + ms <= 2147446784 + kA * 18446744073709551616)
    (ABNDd : a + ms <= ATOP)
    (SG1 : shad (a + 4096) = shad a + 512)
    (SG2 : shad (a + 6144) = shad a + 768)
    (SG3 : (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a)
    (SG4 : shad a + ms / 8 <= 17594333495296)
    (SG5 : 0 <= shlen (n - n mod 8) <= granules n)
    (SG6 : granules n <= shlen (n - n mod 8) + 1)
    (SG7 : 768 + granules n + 256 <= ms / 8)
    (SG8 : shlen (n - n mod 8) = (n - n mod 8) / 8)
    (SG9 : granules n = (n + 7) / 8)
    (kS : Z)
    (ASD : 0 <= kS <= 1)
    (ASDa : a + ms <= shad a + kS * 18446744073709551616)
    (ASDb : shad a + ms / 8 + 8 <= a + (1 - kS) * 18446744073709551616)
    (kN : Z)
    (NBND : 0 <= kN <= 1)
    (NBNDa : al_nodes L + 1048576 <= 2147446784 + kN * 18446744073709551616)
    (NBNDb : 17594333495296 * kN <= al_nodes L)
    (kR : Z)
    (SBND : 0 <= kR <= 1)
    (SBNDa : al_store L + 8388608 <= 2147446784 + kR * 18446744073709551616)
    (SBNDb : 17594333495296 * kR <= al_store L)
    (MU : munch [(bv_unsigned sp + -128 - 1024, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + ms / 8); (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)] m x30)
    (WM : wmono asegs m x30)
    (MUq : munch [(bv_unsigned sp + -128 - 1024, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + 768); (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)] m x30)
    (WMq : wmono asegs m x30)
    (K0 : a + 4096 <> 0)
    (K1 : Z.land (a + 6144) 7 = 0)
    (K2 : a + 6144 + n <= needed_size n + (a + 4096))
    (K3 : t <> 0)
    (DEP' : ADEPOT DI L m1)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : word)
    (IDR : 0 < x < 2 ^ 31)
    (DEP2 : ADEPOT DI L x14)
    (MUp : munch [(bv_unsigned sp + -128 - 592, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + ms / 8)] x14 x30)
    (WMp : wmono asegs x14 x30)
    (HDR : rw_cells asegs x30 (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 17); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 x)])
    (x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 : word)
    (MI : mem_inv asegs x30)
    (PC : stk asegs x30 lo (bv_unsigned sp + -128))
    (SHL' : rw_cells asegs x30 (shad a + 512) [CB (Z.to_nat 256) (repeat (Z_to_bv 8 250) (Z.to_nat 256))])
    (SGX : shad (a + 6144 + 8 * granules n) = shad a + 768 + granules n)
    (SLX : shlen (ms - 6144 - 8 * granules n) = ms / 8 - 768 - granules n)
  , evtF asegs RNG (fun ms' : machine_state => implS asegs RNG (aembed ATOP (poison0 (a + 6144) (n - n mod 8) k)) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x29) TEmpty) (Some x23) TEmpty) (Some x17) (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 (needed_size n))) TEmpty) (Some (Z_to_bv 64 (ms - 6144 - 8 * granules n))) (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x484)))) (TNode (TNode (TNode TEmpty (Some x25) TEmpty) (Some (Z_to_bv 64 n)) (TNode TEmpty (Some (Z_to_bv 64 (a + 6144 + n + 7))) TEmpty)) (Some x15) (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 6128))) TEmpty) (Some x21) (TNode TEmpty (Some x27) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x24) TEmpty) (Some (Z_to_bv 64 (ms - 4096))) (TNode TEmpty (Some (Z_to_bv 64 0)) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 6144))) TEmpty) (Some (Z_to_bv 64 250)) (TNode TEmpty (Some x26) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -128))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 4096))) TEmpty) (Some (Z_to_bv 64 (a + 6144 + 8 * granules n))) (TNode TEmpty (Some (Z_to_bv 64 t)) TEmpty)) (Some x16) (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 6144 + 8 * granules n))) TEmpty) (Some x22) (TNode TEmpty (Some x28) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x494))) fc None x30 (seg_rom asegs)).
Proof.
  intros L RNG R k Q sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m n S t a ms idx SB lo sz pc tb tr fr0 ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v m1 CEIL LO TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS x14 x x30 FR HDRP SHU SHP junkT SHT PCB PMC RELRO PP I32 I64 CX0 CX1 T0 T1 SHT0 SHC SHN SHS SS SZ SZB TB LTB TRF TRU SPS S47 DEP N0 N1 R0 R1 RIMG RSTK RS RNO RST RCTX RT RA RSA KONT NB RZ RSE RSR RSM NSE MSE MSR MSM MSB SPR ALO1 AZ0 kA ABND ABNDa ABNDb ABNDc ABNDd SG1 SG2 SG3 SG4 SG5 SG6 SG7 SG8 SG9 kS ASD ASDa ASDb kN NBND NBNDa NBNDb kR SBND SBNDa SBNDb MU WM MUq WMq K0 K1 K2 K3 DEP' x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 IDR DEP2 MUp WMp HDR x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 MI PC SHL' SGX SLX.
  destruct PCB as (PC1 & PC2 & PC3 & PC4 & PC5 & PC6 & PC7).
  destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
  1: clear SHP.
  2: specialize (SHP M0); rewrite SG2 in SHP; box SHP; carry SHP MUq WMq ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 SHN SHS ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; dlia);
     assert (GLT : shlen (n - n mod 8) + 1 = granules n) by (rewrite SG8, SG9; clear -M0 N; Z.div_mod_to_equations; lia).
  all: clear MUq WMq.
  2: step; call_sp_clr (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        (a + 6144 + 8 * granules n) (ms - 6144 - 8 * granules n) (ms / 8 - 768 - granules n) 250 lo junkT) SHT.
  1: step; call_sp_clr (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        (a + 6144 + 8 * granules n) (ms - 6144 - 8 * granules n) (ms / 8 - 768 - granules n) 250 lo junkT) SHT.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SGX; exact SHT
       | |- shlen _ = _ => exact SLX
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => first [solve_rng | rewrite SGX; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM SG5 SG7 N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P2" G end.
  all: rename POST into ST.
  all: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHT' end.
  all: rewrite SGX in SHT'.
  (* [comment removed for export] *)
  all: step; zstep; zstep.                                       (* [comment removed for export] *)
  all: rewrite (land_align8_48 n) by (clear -N; lia).
  all: step; if_cases K4; [zify_cond K4; exfalso; clear -K4 NB N; Z.div_mod_to_equations; lia| clear K4].   (* [comment removed for export] *)
  all: step; step; step.                                         (* [comment removed for export] *)
  all: step.                                                     (* [comment removed for export] *)
  all: apply evtF_done.
  all: destruct (Z_lt_le_dec (shlen (n - n mod 8)) 65536) as [SM|BG].
  (* [comment removed for export] *)
  1,3: rewrite (poison0_small R (a + 6144) (n - n mod 8) k) by (first [clear -AAL; Z.div_mod_to_equations; lia | rewrite SG8 in SM; clear -SM N; Z.div_mod_to_equations; lia]).
  1,2: iprefix.
  2: call_sp_clr (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (a + 6144) (n - n mod 8) (shlen (n - n mod 8)) 0 lo (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))) SHU.
  1: call_sp_clr (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (a + 6144) (n - n mod 8) (shlen (n - n mod 8)) 0 lo (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))) SHU.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- shlen _ = _ => reflexivity
       | |- _ = 0 -> _ => intros _; exact SM
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- ?G => idtac "REM-P3m" G end.
  1,2: rename POST into ST.
  1,2: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHU' end.
  1,2: rewrite SG2 in SHU'.
  1,2: pose proof (fp_le_refl RNG) as FPLE.
  1,2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMC' : premap_cells mm) end.
  1,3: eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
       repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil.
  (* [comment removed for export] *)
  3,4: eapply (PR R k Q RNG) with (lo := lo).
  all: try lazymatch goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- forall RNG' m', _ => idtac
                            | |- _ => rewrite !(unsigned_lit (bv_unsigned sp + -128)) by (clear -SPR CEIL LO; lia) end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- premap_cells _ => eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- forall i, _ -> _ = None => eapply arelro_frame2; [exact RELRO| exact MU|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- _ <= shlen _ => exact BG
       | |- forall RNG' m', _ => idtac
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- forall RNG' m', _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => unfold PZR_STACK; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- forall RNG' m', _ => idtac | |- ?G => idtac "REM-P3r" G end.
  3,4: intros RNG' mR t0r t1r t2r a0r a1r a2r a3r a4r a5r a6r a7r t3r t4r t5r t6r PRP;
       destruct PRP as (FPLE & FBW & MUr & WMr & MIr & STr & SHU' & RSU & PCr & PMC'); rewrite SG2 in SHU'; rewrite SG2 in RSU;
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in MUr by (clear -SPR CEIL LO; lia);
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in STr by (clear -SPR CEIL LO; lia);
       rewrite SG2 in MUr; unfold PZR_STACK in MUr, STr; iprefix.
  (* [comment removed for export] *)
  3,4: lazymatch type of MU with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MU2 : munch W m0 mm) by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WM2 : wmono asegs m0 mm) by (eapply wmono_trans; [exact WM| exact WMr]);
         clear MU WM; rename MU2 into MU; rename WM2 into WM end end.
  3,4: lazymatch type of MUp with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MUp2 : munch W m0 mm) by (eapply munch_trans; [exact MUp| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WMp2 : wmono asegs m0 mm) by (eapply wmono_trans; [exact WMp| exact WMr]);
         clear MUp WMp; rename MUp2 into MUp; rename WMp2 into WMp end end.
  3,4: xport HDR MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHL' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHT' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG6 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport PP MUr WMr ltac:(clear -SPR CEIL LO SG3; lia).
  4: xport SHP MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 GLT ALO1 ASD ASDa ASDb; dlia).
  3,4: destruct PCr as (PC1' & PC2' & PC3' & PC4' & PC5' & PC6' & PC7').
  (* [comment removed for export] *)
  all: replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x4b8)))) with (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x4b8)) : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
  3,4: clear MUr WMr.
  3,4: pose proof (rng_fp_le _ _ _ _ FPLE RIMG) as RIMGq.   (* [comment removed for export] *)
  4: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
             call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
           | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  3: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
             call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
           | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  2: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
             call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
           | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  1: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
             call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
           | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  all: try clear RIMGq.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- mem_inv _ _ => assumption
       | |- _ = shad _ + _ => rewrite SG2; reflexivity
       | |- _ = (if _ then _ else _) => first [rewrite (proj2 (Z.eqb_eq _ _) M0); reflexivity | rewrite (proj2 (Z.eqb_neq _ _) M0); reflexivity]
       | |- rw_cells _ _ _ _ => assumption
       | |- rw_cells _ _ AddrAU.d___asan_shadow_memory_dynamic_address _ => assumption
       | |- rw_cells _ _ AddrAU.d__ZN6__asan11kHighMemEndE _ => assumption
       | |- rw_cells _ _ AddrAU.d__ZN6__asanL17can_poison_memoryE _ => assumption
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ AddrAU.img_lo _ => first [exact RIMG | unfold rng_aimg; eapply rng_fp_le; [exact FPLE| exact RIMG]]
       | |- ~ _ -> rng _ _ _ => intros _; first [ eapply rng_sub'; [exact RSA|]; clear -SG5 SG7; lia
                                            | eapply rng_sub'; [eapply rng_fp_le; [eassumption| exact RSA]|]; clear -SG5 SG7; lia ]
       | |- ~ _ -> rw_cells _ _ _ _ => first [intros _; assumption | intros NE; exfalso; clear -NE M0; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSR NSE RSR N NB SG5 SG7 ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-PART" G end.
  (* [comment removed for export] *)
  all: try lazymatch goal with H : _ -> rw_cells _ _ _ [C1 (Z_to_bv 8 (_ mod 8))] |- _ => rename H into SHPf end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEPF : ADEPOT DI L mm) by
         (eapply (adi_frame DI); [exact DEP2 | exact MUp | exact WMp |];
          repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq; pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2;
                                     clear -Hq X1 X2 SPR CEIL LO SHN SHS N1 R1 SG3 SG4 SG5 SG7 ALO AHI MSB ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PCF : poison_cells mm) by
         (unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMF : premap_cells mm) by
         (first [ assumption
                | eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                  repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil ]) end.
  all: apply evtF_done; eapply KONT; [| exact IDR].
  all: unfold allocBC_postS; cbv zeta.
  all: lazymatch goal with |- exists id, _ => exists x end; do 17 eexists.
  all: split; [reflexivity|].
  all: split; [exact FPLE|].
  all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|]. all: split; [assumption|]. all: split; [exact IDR|].
  all: split; [exact HDR|].
  all: split; [unfold fill_at; exact SHL'|].
  all: split; [rewrite SG2; exact SHU'|].
  all: split; [rewrite SG2; first [exact SHPf | intros NE; exfalso; clear -NE M0; lia]|].
  all: split; [unfold fill_at; rewrite SG2; exact SHT'|].
  all: split; [exact DEPF| split; [exact PCF| exact PMF]].
Qed.

Lemma allocBC_sec : forall (L : alayout) RNG (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop)
    sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n S t a ms idx SB lo sz pc : Z) (tb : list word) (tr : list Z) (fr0 : list byte)
    (ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word),
  let AB := a + 4096 in let UB := a + 6144 in let size := needed_size n in
  stk asegs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp + -128 - ADEPOT_STACK ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false -> ms = sec_map_size n ->
  (* [comment removed for export] *)
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= t \/ t + 4096 <= a) -> (a + ms <= al_ctx L \/ al_ctx L + 65536 <= a) ->
  (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a) -> (a + ms <= al_store L \/ al_store L + 8388608 <= a) ->
  (* [comment removed for export] *)
  rw_cells asegs m (bv_unsigned sp + -128)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v;
      C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0] ->
  (* [comment removed for export] *)
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 idx)] ->
  rw_cells asegs m (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (shad AB) [CB 256 (repeat (Z_to_bv 8 0) 256)] ->
  rw_cells asegs m (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)]) ->
  (exists junk, rw_cells asegs m (shad UB + granules n) [CB (Z.to_nat (ms / 8 - 768 - granules n)) junk]) ->
  (* [comment removed for export] *)
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x55)) [C1 (Z_to_bv 8 1)] (* [comment removed for export] *) ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 SB)] -> rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)] -> rw_cells asegs m t [C8 (Z_to_bv 64 (al_ctx L))] ->
  AIMG_HI <= al_ctx L -> al_ctx L + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  sclr t 4096 -> sclr (al_ctx L) 65536 -> sclr (al_nodes L) 1048576 -> sclr (al_store L) 8388608 ->
  (* [comment removed for export] *)
  rw_cells asegs m S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr asegs m (S + 16) tb -> length tb = 255%nat -> map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) -> bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT DI L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 -> rng RNG (al_ctx L) 4096 -> rng RNG t 4096 ->
  rng RNG a ms -> rng RNG (shad a) (ms / 8) ->
  (* [comment removed for export] *)
  (forall RNG' m' id rax t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' t3' t4' t5' t6',
     allocBC_postS L RNG sp gp tp F fc n S t a ms lo m RNG' m'
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m' (seg_rom asegs)) ->
     0 < id < 2^31 ->
     implS asegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x2a0)) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
              (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x2a0)) fc None m (seg_rom asegs)).
Proof.
  intros until s11v. cbv zeta.
  intros ST CEIL LO MI TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS FR HDRP HDR SHL SHU SHP [junkT SHT] PC PMC RELRO PP I32 I64
         CT8 TT0 CX0 CX1 T0 T1 SHT0 SHC SHN SHS SS SZ SZB TB LTB TRF TRU SPS S47 DEP N0 N1 R0 R1
         RIMG RSTK RS RNO RST RCTX RT RA RSA KONT. band_lin.   (* [comment removed for export] *)
  unfold AIMG_HI, AINSTANCE, AREQMAX in *.
  pose proof (sec_facts n ltac:(unfold AREQMAX; clear -N; lia) PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB). rewrite <- HMS in MSE, MSR, MSM, MSB.
  word_range sp SPR.
  destruct PC as (PC1 & PC2 & PC3 & PC4 & PC5 & PC6 & PC7).
  rewrite (land_lnot7_eq n) by (clear -N; lia).
  (* [comment removed for export] *)
  pose proof (ablk_lin _ _ ALO) as (ALO1 & AZ0 & _ & _). unfold AIMG_HI in ALO1.   (* [comment removed for export] *)
  destruct (ablk_int _ _ ALO) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd).        (* [comment removed for export] *)
  assert (SG : shad (a + 4096) = shad a + 512 /\ shad (a + 6144) = shad a + 768 /\ (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 0x10007fff8000
               /\ 0 <= shlen (n - n mod 8) <= granules n /\ granules n <= shlen (n - n mod 8) + 1 /\ 768 + granules n + 256 <= ms / 8
               /\ shlen (n - n mod 8) = (n - n mod 8) / 8 /\ granules n = (n + 7) / 8).
  { unfold granules. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF. clear -AAL ABND ABNDa ABNDb ABNDc ABNDd AHI N RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }   (* [comment removed for export] *)
  destruct SG as (SG1 & SG2 & SG3 & SG4 & SG5 & SG6 & SG7 & SG8 & SG9).
  destruct (ablk_shad_int _ _ ALO ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & _ & _).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHN ltac:(clear -N0; unfold AIMG_HI in *; lia) ltac:(clear -N1; lia)) as (kN & NBND & NBNDa & NBNDb).   (* [comment removed for export] *)
  destruct (sclr_int _ _ SHS ltac:(clear -R0; unfold AIMG_HI in *; lia) ltac:(clear -R1; lia)) as (kR & SBND & SBNDa & SBNDb).
  pose proof (munch_refl (allocBC_WS L sp a ms) m) as MU. pose proof (wmono_refl asegs m) as WM.
  (* [comment removed for export] *)
  box TT0. box CT8. box DJT. box DJC. box DJN. box DJS. box DJSB.
  box SHP. box PMC.
  iprefix.
  snapshot [(a + 6128, a + 6144)]%Z MUh WMh.
  (* [comment removed for export] *)
  snapshot [(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + 768);
            (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z MUq WMq.
  step. step. if_cases K0; zify_cond K0. { exfalso. clear -K0 ALO AHI MSR NSE RSR ALO1; lia. }     (* [comment removed for export] *)
  zstep. rewrite RZ. setreg 20 (Z_to_bv 64 (a + 6144)) ltac:(f_equal; clear; lia).   (* [comment removed for export] *)
  zstep. zstep.                                                   (* [comment removed for export] *)
  step. if_cases K1; zify_cond K1.                                (* [comment removed for export] *)
  2: { exfalso. apply K1. change 7 with (2^3 - 1). rewrite zb_land_mask by lia. change (2^3) with 8. clear -AAL. Z.div_mod_to_equations. lia. }
  zstep.                                                          (* [comment removed for export] *)
  step. if_cases K2; zify_cond K2. { exfalso. clear -K2 NSE RSR MSR AHI ALO N ALO1; lia. }   (* [comment removed for export] *)
  lstep.                                                         (* [comment removed for export] *)
  zstep. zstep. zstep. zstep. zstep.                             (* [comment removed for export] *)
  rewrite (Z.shiftr_eq_0 n 32) by (try lia; apply Z.log2_lt_pow2; lia).
  rewrite (Z.shiftr_eq_0 n 48) by (try lia; apply Z.log2_lt_pow2; lia).
  sstep. step. step.                                             (* [comment removed for export] *)
  step. if_lit.                                                  (* [comment removed for export] *)
  zstep. zstep. step. zstep.                                     (* [comment removed for export] *)
  sstep.                                                         (* [comment removed for export] *)
  step. if_cases K3; zify_cond K3. { exfalso. clear -K3 T0 SHT0; lia. }   (* [comment removed for export] *)
  carry TT0 MUh WMh ltac:(with_box DJT lia).
  step.                                                          (* [comment removed for export] *)
  carry CT8 MUh WMh ltac:(with_box DJC lia).
  lstep. zstep. step.                                            (* [comment removed for export] *)
  step. step.                                                    (* [comment removed for export] *)
  clear TT0 CT8.   (* [comment removed for export] *)
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEP' : ADEPOT DI L mm) end.
  { eapply (adi_frame DI); [exact DEP | exact MUh | exact WMh |].
    apply Forall_cons; [|apply Forall_nil]. cbn [fst snd].
    intros x Hx. pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2. clear -Hx X1 X2 SHN SHS ALO MSB ALO1. lia. }
  clear MUh WMh. box HDR. box HDRP.
  box SHL. box SHU. box SHT.          (* [comment removed for export] *)
  box FR. box PC1. box PC2. box PC3. box PC4. box PC5. box PC6. box PC7. box PP. box I32. box I64.   (* [comment removed for export] *)
  snapshot (adepot_W L (bv_unsigned sp + -128)) MUd WMd.
  step. call_sp ((adi_put DI) L RNG).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ = 1 + _ => exact SZ
       | |- u64arr _ _ _ _ => exact TB
       | |- length _ = _ => exact LTB
       | |- map _ _ = _ => exact TRF
       | |- In _ _ => exact TRU
       | |- ADEPOT _ _ _ => exact DEP'
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => solve_rng
       | |- _ => unfold AIMG_HI; clear -SPR CEIL LO SPS S47 SZB N0 N1 R0 R1 SHN SHS CX0 CX1 T0 T1; lia
       end.
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-DEPOT" G end.
  (* [comment removed for export] *)
  lazymatch goal with H : 0 < ?i < 2 ^ 31 |- _ => rename H into IDR end.
  lazymatch goal with H : ADEPOT DI L _ |- _ => rename H into DEP2 end.
  snapshot [(bv_unsigned sp + -128 - 592, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + ms / 8)]%Z MUp WMp.
  carry HDR MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry HDRP MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry FR MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PP MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry I32 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry I64 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC1 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC2 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC3 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC4 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC5 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC6 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC7 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry SHL MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).   (* [comment removed for export] *)
  carry SHU MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  carry SHT MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  clear MUd WMd.
  zstep. zstep. zstep.                                           (* [comment removed for export] *)
  rewrite Z.lor_0_l. rewrite (Z.mod_small x 4294967296) by lia.
  step.                                                          (* [comment removed for export] *)
  step. if_lit.                                                  (* [comment removed for export] *)
  (* [comment removed for export] *)
  eapply evtF_cut.
  { eapply (gaas_sec_spec RNG).
    all: try lazymatch goal with
         | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
         | |- rw_cells _ _ _ _ => first [exact I32 | exact I64 | exact HDRP]
         | |- rng _ AddrAU.img_lo _ => exact RIMG
         | |- rng _ _ _ => eapply rng_sub'; [exact RA|]; clear -MSB; lia
         | |- _ \/ _ => unboxed DJSB
         | |- _ => atop_facts; clear -AAL ALO AHI N NSE RSR MSR MSE MSB SB0 SBH ALO1; lia
         end.
    all: match goal with |- ?G => idtac "REM-GAAS" G end. }
  cbv beta. intros msG ->.
  setreg 8 (Z_to_bv 64 (ms - 4096)) ltac:(f_equal; clear -MSE; lia).
  (* [comment removed for export] *)
  zstep. zstep.                                                  (* [comment removed for export] *)
  setreg 22 (Z_to_bv 64 (a + 6144 + 8 * granules n)) ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (clear -ALO AHI N NSE RSR MSR ALO1; lia); change (2^3) with 8; rewrite SG9; clear -N AAL; Z.div_mod_to_equations; lia).
  zstep. step. step.                                             (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 2048) ltac:(f_equal; clear; lia).
  rewrite SG1 in SHL.
  step. call_sp_clr (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 4096) 2048 256 250 lo (repeat (Z_to_bv 8 0) 256)) SHL.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG1; exact SHL
       | |- shlen _ = _ => reflexivity
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => first [solve_rng | rewrite SG1; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P1" G end.
  rename POST into ST.
  lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHL' end.
  rewrite SG1 in SHL'.
  (* [comment removed for export] *)
  zstep. zstep.                                                  (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (ms - 6144 - 8 * granules n)) ltac:(f_equal; clear -SG7 MSB SG5; Z.div_mod_to_equations; lia).
  step. step.                                                    (* [comment removed for export] *)
  assert (SGX : shad (a + 6144 + 8 * granules n) = shad a + 768 + granules n) by (rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; clear -AAL SG9 N; Z.div_mod_to_equations; lia).
  assert (SLX : shlen (ms - 6144 - 8 * granules n) = ms / 8 - 768 - granules n) by (rewrite shlen_div; clear -MSM SG7; Z.div_mod_to_equations; lia).
  rewrite SG2 in SHU. rewrite SG2 in SHT.
  (* [comment removed for export] *)
  unbox SHP.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (PCB : poison_cells mm) by exact (conj PC1 (conj PC2 (conj PC3 (conj PC4 (conj PC5 (conj PC6 PC7)))))) end.
  clear PC1 PC2 PC3 PC4 PC5 PC6 PC7.
  exact (allocBC_sec_tail L RNG R k Q sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m n S t a ms idx SB lo sz pc tb tr fr0 ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v m1 CEIL LO TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS x14 x x30 FR HDRP SHU SHP junkT SHT PCB PMC RELRO PP I32 I64 CX0 CX1 T0 T1 SHT0 SHC SHN SHS SS SZ SZB TB LTB TRF TRU SPS S47 DEP N0 N1 R0 R1 RIMG RSTK RS RNO RST RCTX RT RA RSA KONT NB RZ RSE RSR RSM NSE MSE MSR MSM MSB SPR ALO1 AZ0 kA ABND ABNDa ABNDb ABNDc ABNDd SG1 SG2 SG3 SG4 SG5 SG6 SG7 SG8 SG9 kS ASD ASDa ASDb kN NBND NBNDa NBNDb kR SBND SBNDa SBNDb MU WM MUq WMq K0 K1 K2 K3 DEP' x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 IDR DEP2 MUp WMp HDR x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 MI PC SHL' SGX SLX).
Qed.
End WithDepot.
End CANSEC1.
