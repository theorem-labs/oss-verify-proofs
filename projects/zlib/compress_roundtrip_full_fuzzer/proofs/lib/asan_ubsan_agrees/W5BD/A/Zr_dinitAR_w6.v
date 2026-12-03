(* W5BD clone (                         ,                       ): W5BR/A/Zr_dinitAR_w6.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/Zr_dinitAR_w6.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* B14 combined 1.4 (                       ): from the b5 copy.  1.4's code here (from the pending zalloc's return
           to the tail jump         to deflateReset        ) is 1.3.1's shifted by +0x120, with two registers in new
   roles (the shadow of s + 5896 in s3, was s5; the shadow of s + 120 in s8, was s3: Zr_dinitAR_w3 at 1.4); the tail
   [diRD6] has 1.4's layout (bi_used junk, a zero pad, high_water 0 at 5952, slid junk, a zero pad), as my ASan 1.4
   W5AR edition.  The walk's script is 1.3.1's. *)
(** * W5AR.A.Zr_dinitAR_w6 — deflateInit2_ on the ASan round-trip image from the pending buffer's allocation
      (       ) to its tail call of deflateReset (       ) (mmap-port,           ; the ASan carry's deflate gap
      classes 1 + 2, road (B), step 3)

    gzio's W5A/A/Zg_dinitGA2.di_w6 at every memory level, level and strategy: pending_buf, pending_buf_size =
    4 * lit_bufsize, the four allocations' NULL checks (none taken: the credit model's allocations succeed),
    sym_buf = pending_buf + lit_bufsize, sym_end = 3 * lit_bufsize - 3, level, strategy, method 8, the 13 restores
    and the tail jump.  NEW. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.Zr_dinitAR_w2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.Zr_dinitAR_w3.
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

(** deflateReset's entry (W5A/A/Z_dresetA.ZA_DRESET; that module's cone holds the red Z_adler32) *)
Definition ZA_DRESET_R : Z := (symaddr (Symbols.Asan.s_deflateReset + 0xb8)%Z).

Section W6.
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

(** the state at deflateReset's entry: pending_buf, pending_buf_size, method, level, strategy (gzio's diA6) *)
Definition diR6 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (Z.shiftl 1 (ml + 6) * 4)); C8 pPO;
   C8 (wz (init_u64 g 40 0)); C4 (wz wr); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0));
   C1 (Z_to_bv 8 8); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (Z.shiftl 1 wb));
   C4 (wz wb); C4 (wz (Z.shiftl 1 wb + -1)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP;
   C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (Z.shiftl 1 (ml + 7))); C4 (wz (ml + 7)); C4 (wz (Z.shiftl 1 (ml + 7) + -1));
   C4 (wz ((ml + 7 + 3 - 1) / 3)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0));
   C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0));
   C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0));
   C4 (wz lv); C4 (wz st); C4 (wz (init_u32 g 204 0)); C4 (wz (swrap32 (init_u32 g 208 0)))].

(** ... and its tail (gzio's diD6): sym_buf, lit_bufsize, sym_end = 3 * lit_bufsize - 3, high_water 0 (1.4 layout) *)
Definition diRD6 (g : Z -> Z) (jks : list byte) (pSB : word) : list cell :=
  [CB 7 (jp jks 5881 7); C8 pSB; C4 (wz (Z.shiftl 1 (ml + 6))); C4 (wz (init_u32 g 5900 0));
   C4 (wz ((Z.shiftl 1 (ml + 6) - 1) * 3)); CB 4 (jp jks 5908 4); C8 (wz (init_u64 g 5912 0)); C8 (wz (init_u64 g 5920 0));
   C4 (wz (init_u32 g 5928 0)); C4 (wz (init_u32 g 5932 0)); C2 (wz (init_u16 g 5936 0)); CB 2 (jp jks 5938 2);
   C4 (wz (swrap32 (init_u32 g 5940 0))); CB 4 (jp jks 5944 4); C4 (wz 0); C8 (wz 0); CB 4 (jp jks 5960 4); C4 (wz 0)].

Definition arw6_postR (ra t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem) (Aw Ap Ah Ab : Z) (pGZ : word)
    : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz S) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6)
              F (wz ZA_DRESET_R) fc None m2 (seg_rom asegs)
      /\ munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
      /\ stk asegs m2 lo sp
      /\ zsh asegs m2 S 14 /\ rw_cells asegs m2 S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv)
      /\ rw_cells asegs m2 As (diR6 g jks (wz S) (wz Ab) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah))
      /\ rw_cells asegs m2 (As + 5881) (diRD6 g jks (wz (Ab + Z.shiftl 1 (ml + 6)))).

(**        : pending_buf = Ab; the NULL checks; sym_buf / sym_end, level, strategy, method; the tail jump *)
Lemma arw6 : forall Σ (Aw Ap Ah Ab : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word) F fc (me : mem)
    (ra : word) (pGZ : word),
  mem_inv asegs me ->
  (forall m', munch [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me m' -> wmono asegs me m' -> ART RT Σ m') ->
  In (As, 5968) (rt_live RT Σ) ->
  0 < Aw < 2^64 -> 0 < Ap < 2^64 -> 0 < Ah < 2^64 -> 0 < Ab /\ Ab + 4 * Z.shiftl 1 (ml + 6) < 2^64 -> stk asegs me lo (sp + -176) ->
  rw_cells asegs me (sp + -176)
    [C8 (wz (Z.shiftr (As + 112) 3 + SHB)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 (wz (As + 8));
     C8 (wz (Z.shiftr (As + 96) 3 + SHB)); C8 (wz (As + 96)); C8 (wz st); C8 (wz lv); C8 (wz (As + 120)); C8 (wz S); C8 s11; C8 s10;
     C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  rw_cells asegs me As (diR2 wr wb ml g jks (wz S) (jw jks 16) (jw jks 32) pGZ (wz Aw) (wz Ap) (wz Ah)) ->
  rw_cells asegs me (As + 5881) (diRD5 ml g jks (jw jks 5888)) ->
  evt asegs (arw6_postR ra t3 t4 t5 t6 F fc me Aw Ap Ah Ab pGZ)
    (MS (mkR (wz DI_RA5R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) (wz Ab) x11 x12 x13 x14 x15 x16 x17
             (wz As) (wz (Z.shiftr (As + 5896) 3 + SHB)) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (As + 112)) (wz (As + 5888))
             (wz (Z.shiftr (As + 120) 3 + SHB)) (wz (As + 5896)) (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
        F (wz DI_RA5R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH RS SEP9 HLV HWR HWB HML HST RAs SEPs SEPzs.
  intros until pGZ. intros MI AM INs RAw RAp RAh RAb STK FR ZSH ZS GA GD. unfold arw6_postR, DI_RA5R, ZA_DRESET_R in *. subst g. prep.
  unfold zs_rawRA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE. cbn [app].
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUlv : bv_unsigned (wz lv) = lv) by (apply unsigned_lit; lia).
  assert (EUst : bv_unsigned (wz st) = st) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (As, As + 212); (As + 5881, As + 5968)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_rawRA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  unfold diR2 in GA. unfold diRD5 in GD.
  zhide.
  zstep. zstep. zstep. zstep. sl. zstep. zs.
  zstep. zstep. zstep. zstep. sl.
  (* B (P4's di_w6): one more instruction between the shadow load and its test *)
  zstep. ck3. zstep. sl. zs. zstep. zs.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. zstep. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. brF. zstep. brF.
  (* B: UBSan's pointer-overflow check of pending_buf + lit_bufsize *)
  zstep. zstep. gdecide_false.
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
  do 14 zstep. release_frame FR STK sp. zstep.
  rewrite ?shl2_mul4R, ?shl1_symR in *.
  apply evt_done. do 11 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [assumption|]. split; [exact ZS|].
  split; [unfold diR6; close_cells GA| unfold diRD6; close_cells GD].
Qed.

End W6.
