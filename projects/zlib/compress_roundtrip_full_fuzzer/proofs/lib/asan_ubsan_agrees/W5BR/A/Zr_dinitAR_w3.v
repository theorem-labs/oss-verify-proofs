(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/Zr_dinitAR_w3.v md5                                  *)
(* B14 combined 1.4 (                       ): from the b5 copy, re-pointed at the 1.4 combined deflateInit2_.  1.4's
   code here is 1.3.1's shifted by +0x120, with high_water stored at s + 5952 (s7 + 64; was 5944) and three registers
   in new roles: s + 96 (then the shadow of s + 5896) in s3 (was s5), the shadow of strm + 64 (then that of s + 120)
   in s8 (was s3), the shadow of strm + 80 in s5 (was s8); s3 = 5968 at the window's return.  Returns: window        ,
   prev        , head        , pending        .  The state is 5968 bytes; its tail [diRD0] / [diRD5] has 1.4's layout
   (A/ZG_dinit_kit.recast_D at 1.4, as my ASan 1.4 W5AR edition).  The walks' scripts are 1.3.1's. *)
(** * W5AR.A.Zr_dinitAR_w3 — deflateInit2_ on the ASan round-trip image between the window's, prev's, head's and
      pending's allocations (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 3)

    gzio's W5A/A/Zg_dinitGA.di_w3 and Zg_dinitGA2.di_w4 / di_w5 at every window / memory level, each ending at
    rt_zalloc's entry (the round trip's strm->zalloc) instead of zcalloc's malloc:
    - [arw3]:         (window = Aw) -> [ZALLOC(strm, w_size, 2)] for prev, return        ;
    - [arw4]:         (prev = Ap) -> [ZALLOC(strm, hash_size, 2)] for head, return        ;
    - [arw5]:         (head = Ah) -> high_water 0, lit_bufsize = 1 << (memLevel + 6) (sllw 64 by memLevel),
      [ZALLOC(strm, lit_bufsize, 4)] for pending, return        .  NEW. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinitAR_w1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinitAR_w2.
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

Definition DI_RA3R : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x428)%Z).
Definition DI_RA4R : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x470)%Z).
Definition DI_RA5R : Z := (symaddr (Symbols.Asan.s_deflateInit2_ + 0x4fc)%Z).

(** the state's tail (5881 .. 5968) as ZALLOC and the memset leave it (A/ZG_dinit_kit.recast_D at 1.4) and after
    high_water / lit_bufsize (diD5) *)
Definition diRD0 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (init_u32 g 5896 0)); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0));
   CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0));
   C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0)));
   CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz (init_u64 g 5944 0)); CB 4 (jp jks 5960 4); C4 (wz 0)].
Definition diRD5 (ml : Z) (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (Z.shiftl 1 (ml + 6))); C4 (wz (init_u32 g 5900 0)); C4 (wz (init_u32 g 5904 0));
   CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0)); C4 (wz (init_u32 g 5928 0));
   C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2); C4 (wz (swrap32 (init_u32 g 5940 0)));
   CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].

Section W3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (S lo sp : Z) (lv wr wb ml st : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HWR : 0 <= wr <= 2.
Hypothesis HWB : 9 <= wb <= 15.
Hypothesis HML : 1 <= ml <= 9.
Hypothesis HST : 0 <= st <= 4.
Variables (As : Z) (jks : list byte) (tp dt : word).
Let g := orc jks.
Hypothesis RAs : 0 < As /\ As mod 16 = 0 /\ As + 5968 <= 2^47 /\ (As + 5968 <= 0x10000 \/ ZA_SEGTOP <= As) /\ As + 5968 <= lo.
Hypothesis SEPs : apart S 112 As 5968.
Hypothesis SEPzs : sh_apart S As 5968.

Local Ltac prep :=
  pose proof (shad_range S ltac:(lia)) as SR; unfold SHB, K_HIGH_SHADOW_hi in SR; pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5); unfold ZA_SEGTOP in RS4;
  pose proof RAs as (RA1 & RA2 & RA3 & RA4 & RA5); unfold ZA_SEGTOP in RA4; pose proof SEPs as SEP1; pose proof SEPzs as SEP4; unfold apart, sh_apart in SEP1, SEP4;
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia);
  pose proof (wsAR_range wb HWB) as RWS; pose proof (hsAR_range ml HML) as RHS; pose proof (lbAR_range ml HML) as RLB;
  unfold wsAR, hsAR, lbAR in RWS, RHS, RLB.

(** B's frame scratch slots (P4's di_w3): [shadow (s + 8)] at sp + 8, [s + 8] at + 16, [shadow (s + 96)] at + 24
    (stored here), [s + 132] at + 32 *)
Definition arw3_postR (ra t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (j0 : list byte) (pGZ pW pP pH : word)
    : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR (wz DI_RA3R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz (Z.shiftl 1 wb)) (wz 2)
                   x13 x14 x15 x16 x17 (wz As) (wz (As + 96)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80))
                   (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB))
                   (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz RZA_ZALLOC_AR) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176)
           [CB 8 j0; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132));
            C8 (wz st); C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
            C8 s2; C8 s1; C8 s0; C8 ra]
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ pW pP pH).

(**        : window = Aw; ZALLOC(opaque, w_size, 2) for prev *)
Lemma arw3 : forall Σ (Aw : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem) (j0 j3 : list byte)
    (ra : word) (pGZ pP pH : word),
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') ->
  In (As, 5968) (rt_live RT Σ) -> 0 <= Aw < 2^64 ->
  rw_cells asegs me (sp + -176)
    [CB 8 j0; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); CB 8 j3; C8 (wz (As + 132)); C8 (wz st);
     C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
     C8 s0; C8 ra] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  rw_cells asegs me As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (jw jks 96) pP pH) ->
  evt asegs (arw3_postR ra t3 t4 t5 t6 F fc me j0 pGZ (wz Aw) pP pH)
    (MS (mkR (wz DI_RA2R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz Aw) x11 x12 x13 x14 x15 x16 x17
             (wz As) (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80)) (wz (Z.shiftr (As + 132) 3 + SHB))
             (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB))
             t3 t4 t5 t6)
        F (wz DI_RA2R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HWB HML HST RAs SEPs SEPzs.
  intros until pH. intros MI AM INs RAw FR ZSH ZS GA. unfold arw3_postR, DI_RA2R, DI_RA3R, RZA_ZALLOC_AR, RtImageB.rtb_zalloc_entry in *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawRA, zs_pub, RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in ZS. cbn [app] in ZS. unfold diR2 in GA.
  zhide.
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep.
  rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.
  apply evt_done. do 10 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diR2. close_cells GA.
Qed.

Definition arw4_postR (ra t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (pGZ pW pP pH : word)
    : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR (wz DI_RA4R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz (Z.shiftl 1 (ml + 7)))
                   (wz 2) x13 x14 x15 x16 x17 (wz As) (wz (As + 96)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (As + 112)) (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB))
                   (wz (Z.shiftr (As + 80) 3 + SHB)) (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz RZA_ZALLOC_AR) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176)
           [C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8));
            C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz st); C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9;
            C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ pW pP pH).

(**        : prev = Ap; ZALLOC(opaque, hash_size, 2) for head (B: [shadow (s + 112)] to sp + 0) *)
Lemma arw4 : forall Σ (Ap : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem) (j0 : list byte)
    (ra : word) (pGZ pW pH : word),
  mem_inv asegs me -> (forall m', munch [(lo, sp); (As, As + 212)] me m' -> wmono asegs me m' -> ART RT Σ m') ->
  In (As, 5968) (rt_live RT Σ) -> 0 <= Ap < 2^64 ->
  rw_cells asegs me (sp + -176)
    [CB 8 j0; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132));
     C8 (wz st); C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
     C8 s2; C8 s1; C8 s0; C8 ra] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  rw_cells asegs me As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ pW (jw jks 112) pH) ->
  evt asegs (arw4_postR ra t3 t4 t5 t6 F fc me pGZ pW (wz Ap) pH)
    (MS (mkR (wz DI_RA3R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz Ap) x11 x12 x13 x14 x15 x16 x17
             (wz As) (wz (As + 96)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 80))
             (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) (wz SHB)
             (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz DI_RA3R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HWB HML HST RAs SEPs SEPzs.
  intros until pH. intros MI AM INs RAp FR ZSH ZS GA. unfold arw4_postR, DI_RA3R, DI_RA4R, RZA_ZALLOC_AR, RtImageB.rtb_zalloc_entry in *. subst g. prep.
  pose proof (munch_refl [(lo, sp); (As, As + 212)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawRA, zs_pub, RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in ZS. cbn [app] in ZS.
  unfold diR2 in GA.
  zhide.
  zstep. ck3. sl. zs.
  zstep. sl. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs. zstep.
  zstep.
  rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.
  apply evt_done. do 10 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. unfold diR2. close_cells GA.
Qed.

Definition arw5_postR (ra t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (pGZ pW pP pH : word)
    : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR (wz DI_RA5R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz (Z.shiftl 1 (ml + 6)))
                   (wz 4) x13 x14 x15 x16 x17 (wz As) (wz (Z.shiftr (As + 5896) 3 + SHB)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (As + 112)) (wz (As + 5888)) (wz (Z.shiftr (As + 120) 3 + SHB)) (wz (As + 5896)) (wz SHB)
                   (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz RZA_ZALLOC_AR) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (sp + -176)
           [C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8));
            C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 96)); C8 (wz st); C8 (wz lv); C8 (wz (As + 120)); C8 (wz S); C8 s11; C8 s10;
            C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ pW pP pH)
      /\ rw_cells asegs m2 (As + 5881) (diRD5 ml g jks (jw jks 5888)).

(**        : head = Ah; high_water = 0 (1.4: at s + 5952); lit_bufsize = 1 << (memLevel + 6); ZALLOC(opaque, lit_bufsize, 4) for pending *)
Lemma arw5 : forall Σ (Ah : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem)
    (ra : word) (pGZ pW pP : word),
  mem_inv asegs me ->
  (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono asegs me m' -> ART RT Σ m') ->
  In (As, 5968) (rt_live RT Σ) -> 0 <= Ah < 2^64 ->
  rw_cells asegs me (sp + -176)
    [C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8));
     C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 132)); C8 (wz st); C8 (wz lv); C8 (wz ml); C8 (wz S); C8 s11; C8 s10; C8 s9;
     C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  rw_cells asegs me As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ pW pP (jw jks 120)) ->
  rw_cells asegs me (As + 5881) (diRD0 g jks (jw jks 5888)) ->
  evt asegs (arw5_postR ra t3 t4 t5 t6 F fc me pGZ pW pP (wz Ah))
    (MS (mkR (wz DI_RA4R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz Ah) x11 x12 x13 x14 x15 x16 x17
             (wz As) (wz (As + 96)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112))
             (wz (Z.shiftr (As + 132) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz (Z.shiftr (As + 80) 3 + SHB)) (wz SHB)
             (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz DI_RA4R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HWB HML HST RAs SEPs SEPzs.
  intros until pP. intros MI AM INs RAh FR ZSH ZS GA GD. unfold arw5_postR, DI_RA4R, DI_RA5R, RZA_ZALLOC_AR, RtImageB.rtb_zalloc_entry in *. subst g. prep.
  assert (EUml : bv_unsigned (wz ml) = ml) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawRA, zs_pub, RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in ZS. cbn [app] in ZS.
  unfold diR2 in GA. unfold diRD0 in GD.
  zhide.
  (* B (P4's di_w5): [s + 96] to sp + 32 first, then head; lit_bufsize's shadow check reads memLevel from sp + 56 *)
  zstep. zstep. zstep. zstep. sl.
  zs. zstep. zstep. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. sl.
  zs.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zs.
  zstep. sl. zs. zstep. sl.
  zstep. zstep. zstep. zstep. zstep.
  rewrite ?(sw_shl64R ml ltac:(lia)) in *.
  apply evt_done. do 10 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact FR|]. split; [assumption|]. split; [unfold diR2; close_cells GA| unfold diRD5; close_cells GD].
Qed.

End W3.
