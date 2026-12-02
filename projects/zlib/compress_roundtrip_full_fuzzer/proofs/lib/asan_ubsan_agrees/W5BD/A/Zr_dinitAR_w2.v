(* W5BD clone (                         ,                       ): W5BR/A/Zr_dinitAR_w2.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR B port (mmap-port           ): B twin of                        md5                                 , re-walked on
   P4's W5B/A/Zg_dinitGA.di_w2 (the RT-both image's deflateInit2_ at gzio's settings) *)
(** * W5BR.A.Zr_dinitAR_w2 — deflateInit2_ on the RT-both round-trip image from the state's allocation (       ) to the
      window's (mmap-port,           ; the B twin of                     )

    P4's di_w2 at every window / memory level: [strm->state = s] (with UBSan's alignment check of s), [s->strm],
    status INIT_STATE, wrap, gzhead NULL, w_bits / w_size / w_mask, hash_bits / hash_size / hash_mask / hash_shift
    (the sllw / mul-171 forms by ZAr_dinit_kit's sw_shl1R / sw_shl128R / hshift_magicR), then
    [ZALLOC(strm, w_size, 2)] through strm->zalloc = rt_zalloc, return        .
    On B the window bits arrive fixed (8 -> 9) in s6 (                    's [w9R]), so the A twin's [arw2b] seam is
    gone: [arw2] is one walk.  The frame's scratch slots differ from A's: B keeps [shadow (s + 8)] at sp + 8, [s + 8]
    at sp + 16 and [s + 132] at sp + 32 (A: s + 132 at sp + 0, the other two at sp + 16 / + 24). *)
(* B14 combined 1.4 (                       ): from the b5 copy, with my ASan 1.4 W5AR edition's split.  1.4's
   deflateInit2_ (       ) calls memset(s, 0, 5968) (B: the whole state, zlib 1.4's zmemzero; ASan's compiler made it
   memset(s + 8, 0, 5960)) right after the state's zalloc (return        ), and no longer stores gzhead (the memset
   left it 0).  The walk splits at the memset: [arw2] ends at the interceptor's entry ([arw2_memsetR]; registers only),
   [arw2b] starts at its return         with the gzhead word 0 (premise); the composition applies the interceptor
   between them and recasts the state at the zero fill.  The registers: s3 = 5968, s4 = strm + 80, s5 its shadow,
   s6 the wrap (then s + 80), s7 the window bits (then the shadow of s + 132), s8 the shadow of strm + 64, s9 the
   shadow of s + 80.  Window zalloc's return        ; the state is 5968 bytes. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.ZAr_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.Zr_dinitAR_w1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].

Definition DI_RA2R : Z := (symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x368)%Z).
(** 1.4: memset(s, 0, 5968)'s return *)
Definition DI_RA2aR : Z := (symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x1f0)%Z).

Section W2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (S lo sp : Z) (lv wr ml st : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HWR : 0 <= wr <= 2.
Hypothesis HML : 1 <= ml <= 9.
Hypothesis HST : 0 <= st <= 4.
Variables (As : Z) (jks : list byte) (tp dt : word).
Let g := orc jks.
Hypothesis RAs : 0 < As /\ As mod 16 = 0 /\ As + 5968 <= 2^47 /\ (As + 5968 <= 0x10000 \/ ZA_SEGTOP <= As) /\ As + 5968 <= lo.
Hypothesis SEPs : apart S 112 As 5968.
Hypothesis SEPzs : sh_apart S As 5968.

(** at rt_zalloc's entry for the window: ra =        , a1 = w_size, a2 = 2; the frame's scratch slots at B's offsets;
    1.4's registers: s3 = 5968, s4 = strm + 80, s5 its shadow, s6 = s + 80, s7 the shadow of s + 132, s8 the shadow of
    strm + 64, s9 the shadow of s + 80 *)
Definition arw2_postR (wb : Z) (ra t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (j0 j3 : list byte)
    : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR (wz DI_RA2R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz (Z.shiftl 1 wb)) (wz 2)
                   x13 x14 x15 x16 x17 (wz As) (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80))
                   (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB))
                   (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZA_ZCALLOC) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (S, S + 112); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176)
           [CB 8 j0; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j3; C8 (wz (As + 132)); C8 (wz st);
            C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
            C8 s0; C8 ra]
      /\ rw_cells asegs m2 S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) /\ zsh asegs m2 S 14
      /\ rw_cells asegs m2 As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) (wz 0) (jw jks 96) (jw jks 112) (jw jks 120)).

(** 1.4: from memset's return (       ): s7 = the state's window bits [wb]; the state's bytes are the memset's zeros,
    so its gzhead word (56) is 0 and is no longer stored *)
Lemma arw2b : forall Σ (wb : Z) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem)
    (j0 j1 j2 j3 j4 : list byte) (ra jstate : word),
  9 <= wb <= 15 -> mem_inv asegs me ->
  (forall m', munch [(lo, sp); (S, S + 112); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') ->
  In (As, 5968) (rt_live RT Σ) ->
  rw_cells asegs me (sp + -176) (dfr_frame j0 j1 j2 j3 j4 (wz st) (wz lv) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs me S (zs_rawRJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) -> zsh asegs me S 14 ->
  rw_cells asegs me As (diR0 g jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)) ->
  jw jks 56 = wz 0 ->
  evt asegs (arw2_postR wb ra t3 t4 t5 t6 F fc me j0 j3)
    (MS (mkR (wz DI_RA2aR) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz As) (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz wr) (wz wb) (wz (Z.shiftr (S + 64) 3 + SHB)) s9
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz DI_RA2aR) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HML HST RAs SEPs SEPzs.
  intros until jstate. intros HWB MI AM INs FR ZS ZSH GA GZ0.
  unfold arw2_postR, DI_RA2R, DI_RA2aR, ZA_ZCALLOC, dfr_frame in *. subst g.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4. pose proof SEPs as SEP1. pose proof SEPzs as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EUwb : bv_unsigned (wz wb) = wb) by (apply unsigned_lit; lia).
  assert (EUml : bv_unsigned (wz ml) = ml) by (apply unsigned_lit; lia).
  assert (EUAs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawRJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS. unfold diR0 in GA. rewrite GZ0 in GA.
  unfold zs_rawRA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE. cbn [app].
  zhide.
  (* strm->state = s (shadow of strm + 56; s's alignment), s->strm = strm *)
  zs. zstep. ck3. sl.
  zstep. zs. zs. al8 As. gF.
  ck3. sl. zstep. zs.
  (* status = INIT_STATE (4-byte check of s + 8) *)
  zstep. zstep. zstep. zstep. sl. zstep. zstep. zs.
  (* wrap (s + 48) *)
  ck3. sl. zs.
  (* 1.4: gzhead is no longer stored: the memset left it 0 (GZ0) *)
  (* w_bits (s + 84) *)
  zstep. ck3. sl. zs.
  (* w_size = 1 << w_bits (s + 80), w_mask (s + 88) *)
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  zs. zstep. zstep. zs. ck3. sl.
  (* hash_bits = memLevel + 7 (s + 136), hash_size = 128 << memLevel (s + 132) *)
  zs. zstep. zstep. zs. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zs. zstep. zstep. sl.
  (* hash_mask (s + 140), hash_shift (s + 144) *)
  zstep. zstep. zs. ck3. sl.
  zstep. zstep. zstep. zstep. zstep. zs.
  (* zalloc / opaque shadows; ZALLOC(opaque, w_size, 2) through strm->zalloc (s1 = strm + 64) *)
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep.
  rewrite ?(sw_shl1R wb ltac:(lia)), ?(sw_shl128R ml ltac:(lia)), ?(hshift_magicR ml ltac:(lia)) in *.
  apply evt_done. do 10 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [exact ZS|]. split; [assumption|].
  unfold diR2. close_cells GA.
Qed.

(** 1.4: from         (rt_zalloc's return with the state [As]) at the arms' window [w] (s7 holds [w9R w]) to the
    memset interceptor's entry for memset(s, 0, 5968) (return        ): s2 = s; registers only, the memory unchanged *)
Definition arw2_memsetR (w : Z) (x5 x6 x7 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR (wz DI_RA2aR) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz As) (wz 0) (wz 5968)
      x13 x14 x15 x16 x17 (wz As) (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz wr) (wz (w9R w))
      (wz (Z.shiftr (S + 64) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6.

Lemma arw2 : forall (w : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem),
  8 <= w <= 15 ->
  evt asegs (fun ms => ms = MS (arw2_memsetR w x5 x6 x7 x13 x14 x15 x16 x17 t3 t4 t5 t6) F (wz e_asan_memset) fc None me
                               (seg_rom asegs))
    (MS (mkR (wz DI_RA1R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz As) x11 x12 x13 x14 x15 x16 x17
             s2 (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz wr) (wz (w9R w)) (wz (Z.shiftr (S + 64) 3 + SHB)) s9
             (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz DI_RA1R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HML HST RAs SEPs SEPzs.
  intros until me. intros HW. unfold DI_RA1R, arw2_memsetR, DI_RA2aR, e_asan_memset in *.
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5). unfold ZA_SEGTOP in RA4.
  assert (EUAs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  (* s = the state; s == Z_NULL? *)
  zstep. zstep. zstep. brF.
  (* memset(s, 0, 5968): mv a0, s2; li a1, 0; mv a2, s3; jal *)
  do 4 zstep. apply evt_done. reflexivity.
Qed.

End W2.
