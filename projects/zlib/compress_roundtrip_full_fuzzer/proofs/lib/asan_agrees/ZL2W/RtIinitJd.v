(** * ZL2W.RtIinitJd — inflateInit_ on the ASan round-trip image at J, at zlib's DEFAULT allocator (zcalloc), against
      the model act [RMSA.zcalloc_sA SIZEOF_inflate_state] of ZL2/RtMSpecA's rzc_specA uncompress2.  ASan 1.4 edition
      (            ,           ; the 1.3.1 text:                        ,                           s2).

    1.4 (a14/img14-asan-iinit2-9e41c-9e818.dis): inflateInit_ (       ) is `mv a3,a2; mv a2,a1; li a1,15;
    j inflateInit2_`, so uncompress2's inflateInit_ IS inflateInit2_ at windowBits 15.  With zalloc / zfree / opaque
    zeroed, inflateInit2_ takes the default arms (S + 64 := zcalloc        , S + 80 := 0, S + 72 := zcfree        )
    and ZALLOC(opaque, 1, 7176) is zcalloc, which tail-calls malloc with ra =        .  That site IS in ALLOC_RAS at
    1.4 (s0 = strm + 80 lies in uncompress2_z's fake frame, below sp, so the chain stops at once), so malloc is
          's plain core [malloc_coreJ], not 1.3.1's chain core: the section hypothesis is MALLC (1.3.1: MALLCH) and the
    statement drops the chain premise, as my W5A/A/Zlib_iface         's inflateInit_cpsA does.
    The proof:
    - [iid_w1F] (NEW, below): inflateInit_'s 4 instructions, inflateInit2_ to its ZALLOC on the default arms, then
      zcalloc's 4 instructions to malloc's entry (the stream in the held fake frame, as IA_InitRF);
    - malloc by JM_bind on MALLC (the model's a_malloc_k 7176);
    - the rest of inflateInit2_ (memset of the state, inflateReset, the stream's memset, the return) is
      ZL2W/RtIinitJ.iinit_tail14 at (zcalloc, zcfree) and windowBits 15, inside RtC2Kit's JM_cpsV2;
    - the post zr_iA: g-residue's W5A/A/ZG_iinit_kit 1.4 [iinit_IST14A] (the state), the stream's private cells from
      iar_repR14, ZG/ZTaintI's IREL_init, ty16_init / ty32_init, PATIq0.
    Not ported (B; no citer at 1.4 in w14a16rw): 1.3.1's W5A/A/Z_iinitA / Z_iinitA2 (the walk of an inlined
    inflateInit_, gone at 1.4; this text was their only citer). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Progress Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtC2Kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_iinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ireset2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_iinit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
(* the walk tactics of IA_InitR's segments: zs (A/ZG_dkit), ck3 / sl / brF (W5A/A/Z_dresetA) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dresetA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_iinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_Kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_InitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_InitT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA RtIinitJ14_cells RtIinitJ.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
(* kitfix4 alias stage: Module ZIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState expanded *)

(** inflateInit_'s stream as uncompress2 hands it over: zalloc / zfree / opaque NULL *)
Definition iad_strm0 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].

(** zcalloc's malloc return address (inflateInit2_'s ZALLOC return) is an allocation site at 1.4 *)
Lemma iad_raz : In IAR_IINIT_RA14 ALLOC_RAS.
Proof. unfold IAR_IINIT_RA14, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). Qed.

(** inflateInit2_'s return (an ia_ret_fc at an fcsr0) as RetF's ret_stF *)
Lemma iad_ret_stF : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v (fc : fcsr0) m' ms,
  ia_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v (fcv fc) m' ms ->
  ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms.
Proof.
  intros until ms. intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & E).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc. exact E.
Qed.

Section IIDW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (sp lo S Sf : Z) (kf : nat) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 112 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sf <= S /\ S + 112 <= Sf + fs_size kf - 8.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.

(** ASan 1.4: inflateInit_'s entry to malloc's entry.  inflateInit_: a3 := 112, a2 := version, a1 := 15, j
    inflateInit2_.  inflateInit2_ as IA_InitRF.ii_w1RF up to msg := NULL, then the default arms: zalloc NULL, so
    S + 64 := zcalloc; opaque := NULL (S + 80); zfree NULL, so S + 72 := zcfree; then ZALLOC(opaque, 1, 7176) is
    [jalr a3] to zcalloc (ra        ), which computes 1 * 7176 and jumps to malloc. *)
Lemma iid_w1F : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jmsg jstate : word) (jrest : list byte) (vb : byte) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ) ->
  ro_cells asegs m (shad A_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  rw_cells asegs m S (iad_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  zsh asegs m S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (x4 x5 x6 x7 : word) (j0 : list byte),
      ms = MS (mkR (wz IAR_IINIT_RA14) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176)
                   (wz ZA_ZCALLOC) x4 x5 x6 x7 s2 (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15) t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp); (S + 48, S + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 (sp + -112) (ia_saved14 j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (iar_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_inflateInit_) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros STK CC MI HA LOW ING VB VBOK CELLS ZSH.
  unfold e_inflateInit_, IAR_IINIT_RA14, A_ZVERSION, ZA_ZCALLOC, ZA_ZCFREE, e_malloc, ia_saved14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range 146176 ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 112, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp); (S + 48, S + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold iad_strm0, zs_pub in CELLS. cbn [app] in CELLS.
  carve_frame 112%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* inflateInit_: mv a3,a2; mv a2,a1; li a1,15; j inflateInit2_ *)
  zstep. zstep. zstep. zstep.
  (* inflateInit2_: the frame, 13 saves, a4 := -6, version non-NULL *)
  zstep. do 13 zstep.
  zstep. zstep. brF.
  (* the shadow GOT read, the version byte's shadow *)
  zstep. zstep. clear G1. zstep.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes asegs mm (wz (Z.shiftr 146176 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at asegs mm (shad 146176) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia.
  zstep.
  destruct VBOK as [H0 | H1];
    [ rewrite H0; if_false
    | ifT; zstep; change (Z.land 146176 7) with 0; zstep; ifT_s ].
  (* stream_size 112, version[0] '1', strm non-NULL *)
  all: zstep; zstep; try brF.
  all: zstep; zstep; zstep; try brF.
  all: zstep; try brF.
  (* msg = NULL *)
  all: zstep; ck3; sl; zs.
  (* zalloc NULL: add s4; check; ld; add s0,a0,80;              not taken; its shadow again; zalloc := zcalloc *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; zs.
  (* opaque := NULL (S + 80, its shadow first) *)
  all: ck3; sl; zs.
  (* zfree NULL: add s1; check; ld;              not taken; its shadow again; zfree := zcfree *)
  all: zstep; ck3; sl; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; zs.
  (*        : zalloc's shadow again; s11 := 15; opaque's shadow *)
  all: zstep; sl.
  all: zstep; ck3; sl.
  (*        : s3 := strm; zalloc and opaque loaded; ZALLOC(opaque, 1, 7176) = the indirect call of zcalloc *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  (* zcalloc: mul a0,a2,a1; sll; srl; j malloc *)
  all: zstep; zstep; zstep; zstep.
  all: apply evt_done; do 6 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|]; split; [exact FR|].
  all: unfold iar_strm1, zs_pub; cbn [app]; exact CELLS.
Qed.
End IIDW.

Section IINITJD.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** 1.4: the plain malloc core (        is in ALLOC_RAS); 1.3.1 took the chain core MALLCH *)
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Definition iinitJd_post (R : zrepsA) (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (S ni ai no ao : Z) (p1 p2 : list byte) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
  : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => exists As : Z,
    r = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA As, As)
    /\ (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms'
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Progress.start
              (fun i a t o b z => rw_cells asegs m' S (zs_pub i a t o b z p1 p2))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R)
                 S (i_chunks None As) (i_init za)) m' ni ai 0 no ao 0 false)
    /\ rt_live RT Σ' = i_chunks None As ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_IINIT_COST <= rt_credit RT Σ'
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s.

(** 1.4: inflateInit_cpsA's pre (Zlib_iface 08e0eefe: no chain premise) without the CPS class *)
Definition inflateInit_JdStmt (R : zrepsA) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state) s
    (iinitJd_post R Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S ni ai no ao p1 p2 s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_inflateInit_ m).
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

Local Transparent the_zapi.
Theorem inflateInit_JdA : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflateInit_JdStmt R.
Proof using CE__ AR__ step nexit silent MR RT AF MALLC MR_mat MR_P MSET.
  intros R RD. unfold inflateInit_JdStmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2
    jmsg jstate jrest lo st.
  intros -> -> -> -> CELLS0 SOK ENV LVM CRED.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM & CEIL).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (Sg0 & SgR & SgI & _).
  pose proof (af_frames_hi RT AF Σ m f k ART0 INf) as FHI.
  pose proof (af_frames_align RT AF Σ m f k ART0 INf) as (_ & FSEG).
  unf. unfold SEGTOP_A in SgI, FSEG.
  assert (G_SHI : 0x5fc000 <= S) by lia.
  assert (G_LO : lo + 112 <= sp_) by lia.
  assert (G_LOR : lo + 256 + RT_STACK <= sp_) by (unfold RT_STACK; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by (unfold ZA_SEGTOP; lia).
  assert (RGx : f <= S /\ S + 112 <= f + fs_size k - 8) by lia.
  pose proof (RtIinitJ.shad_frame_facts S f (fs_size k) lo Hf1 Hf2 S8 Sg0 FHI ltac:(lia) G_LOS) as (SHF1 & SHF2 & SHF3 & SHF4).
  assert (SHS0 : 0 <= shad S /\ shad S + 14 < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (ZSH0 : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  (* version[0]'s shadow byte: RT_iface's ACC_LITS row 27, (       , ..) *)
  pose proof (af_acc_lits RT AF Σ m ART0) as LITS. do 27 (apply Forall_inv_tail in LITS). apply Forall_inv in LITS. cbn [fst snd] in LITS.
  destruct (LITS 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear LITS.
  assert (VB : ro_cells asegs m (shad A_ZVERSION) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (HV8 : A_ZVERSION mod 8 = 0) by reflexivity.
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (change 146176 with A_ZVERSION in VBOK; unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).

  (* entry to malloc's entry through zcalloc *)
  pose proof (iid_w1F RT AF sp_ lo S f k gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH RSx RGx SHF4 SHF3
                Σ ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jmsg jstate jrest vb F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INf VB VBOK' CELLS0 ZSH0) as W.
  rewrite <- ESP in W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms1 (m1 & x4 & x5 & x6 & x7 & j0 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1). clear VB VBSH VBOK VBOK'.
  assert (EU112 : bv_unsigned (wz (sp_ + -112)) = sp_ + -112) by (apply unsigned_lit; lia).
  assert (WC1 : wclient [(sp_ - 112, sp_); (S + 48, S + 88)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. split; [exact INf| lia]. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (ZSH1 : zsh asegs m1 S 14).
  { apply (zsh_munch asegs _ m m1 S 14 ZSH0 MU1). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  assert (EIS : z_isize za = 7176) by reflexivity.

  (* malloc(7176) at J: the model's a_malloc_k *)
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state with 7176.
  eapply (JM_bind step nexit silent MR RT).
  { apply (MALLC Σ (wz IAR_IINIT_RA14) (wz (sp_ + -112)) gp (wz TP_A) t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176)
             (wz 1) (wz 7176) (wz ZA_ZCALLOC) x4 x5 x6 x7 s2 (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
             (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15) t3 t4 t5 t6 F fc m1 st 7176 lo).
    - lia.
    - reflexivity.
    - reflexivity.
    - lia.
    - unfold ZA_IINIT_COST in CRED. rewrite EIS in CRED. lia.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - unfold unwind_ok. rewrite EU112. rewrite (unsigned_lit IAR_IINIT_RA14) by (unfold IAR_IINIT_RA14; lia).
      split; [exact iad_raz| left; rewrite unsigned_lit by lia; lia]. }
  intros A st2 Σ1 ms2 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WRs & ACCs & LV1 & FRS1 & SP1 & VSH1 & CR1 & A0 & A16 & AT & SO1).
  cbv beta.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU112 in ST2, PRES2. rewrite (ret_pc_even IAR_IINIT_RA14) by (unfold IAR_IINIT_RA14; solve [lia | reflexivity]).
  (* the rest is machine only: a cps contract, the model's act then its final return [Some (bA A, A)] *)
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.JM_cpsV2P step nexit silent MR RT MR_mat MR_P) with
    (Rp := fun Σ' Pm => Σ' = Σ1 /\ forall ms, Pm ms -> exists m', ret_stF ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
               /\ rt_after RT Σ1 (bv_unsigned sp) lo m m'
               /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
               /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
               /\ Zlib_iface.zr_iA R m' S (i_chunks None A) (i_init za)).
  2: { intros Σ' Pm HR mo HM0. cbv beta in HR. rewrite (proj1 HR). exact HM0. }
  2: { intros Σ' Pm ms' (-> & HP) Pms. destruct (HP ms' Pms) as (m' & RET & AFT & PRS & PUBm & REP).
       apply JM_ret. unfold iinitJd_post.
       exists A. split; [reflexivity|].
       split; [exists m'; split; [exact RET|]; split; [exact AFT|]; split; [exact PRS|]; split; [exact PUBm| exact REP]|].
       split; [cbn [i_chunks z_wsize z_isize the_zapi zinst app]; exact LV1|].
       split; [exact FRS1|]. split; [exact SP1|]. split; [exact VSH1|].
       split; [rewrite CR1; unfold ZA_IINIT_COST; rewrite EIS; lia| exact SO1]. }
  intros PMc FDO MST.
  assert (INA1 : In (A, 7176) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
  assert (ING1 : In (f, k) (rt_frames RT Σ1)) by (rewrite FRS1; exact INf).
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  pose proof (af_live_range RT AF Σ1 m2 A 7176 ART2 INA1) as (AR0 & AR1 & AR2). rewrite SP1 in AR1.
  pose proof (af_frames_range RT AF Σ1 m2 f k ART2 ING1) as (_ & _ & _ & FRL1). pose proof (FRL1 A 7176 INA1) as SA0. clear FRL1.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 f k ART2 ING1) A 7176 INA1) as SHA0.
  unf.
  assert (ALO : A + 7176 <= lo) by lia.
  assert (SA : S + 112 <= A \/ A + 7176 <= S) by lia.
  assert (SHA : A + 7176 <= shad S \/ shad S + 14 <= A) by lia.
  assert (NCs : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (A <= a < A + 7176)).
  { intros a Ha. apply (ii_fresh_nclient RT AF Σ1 m2 A 7176 (rt_live RT Σ) sp_ a ART2 LV1 ltac:(lia)). rewrite FRS1. exact Ha. }
  assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) -> agree_on P m1 m2)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
  assert (FR2 : rw_cells asegs m2 (sp_ + -112) (ia_saved14 j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. unfold ia_saved14 in Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP. lia. }
  assert (CELLS2 : rw_cells asegs m2 S (iar_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ CELLS1). apply KEEP2. intros x Hx. unfold iar_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; right; left. exists f, k. split; [exact INf| lia]. }
  clear KEEP2 FR1 CELLS1.
  assert (ZSH2 : zsh asegs m2 S 14).
  { apply (zsh_agree asegs m1 m2 S 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply PRES2.
    unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf| lia]. }

  (* the rest of inflateInit2_: RtIinitJ.iinit_tail14 at (zcalloc, zcfree), windowBits 15 *)
  eapply cps_conseq.
  { exact (RtIinitJ.iinit_tail14 RT AF MSET Σ1 PMc sp_ lo S f k A 15 ZA_ZCALLOC ZA_ZCFREE gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jstate j0 jrest ni ai ti no ao to p1 p2 F2 fc m2
             FDO MST ltac:(unfold iar_wb_ok; lia) iar_zpair_zc G_LOR G_LOS G_SPH SPA RSx RGx SHF4 SHF3 ART2 MI2 ST2 LOW1 ING1 INA1 A0 A16
             WRs ACCs FR2 CELLS2 ZSH2). }
  { intros c0 H0. exact H0. }
  intros c (Σ' & Pm & HA & -> & HP). exists Σ1, Pm. split; [exact HA|]. split; [reflexivity|].
  intros ms Pms. destruct (HP ms Pms) as (m' & RET & ART' & MI' & WM' & ST' & PRT & PUB' & REP' & _).
  exists m'. split; [rewrite ESP; change (wint Z_OK) with (wz 0); exact (iad_ret_stF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc _ _ RET)|].
  split.
  { split; [exact ART'|]. split; [exact MI'|]. split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM'))| exact ST']. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
    pose proof (NCs _ Ha) as NA.
    rewrite (PRT a).
    - rewrite (PRES2 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      apply MU1. cbn [outside]. repeat split; lia.
    - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV1; right; exact He| intros e He; rewrite FRS1; exact He| lia].
    - cbn [outside]. repeat split; lia. }
  split; [exact PUB'|].

  (* the representation: Z_zriA.zr_iA at the fresh state of windowBits 15 *)
  rewrite RD. destruct REP' as ((GA & GZ & GT) & (jdt & jad & jrs & HP')).
  destruct Z_iinit.zi_init_z as (EMSG & EADL & _ & _).
  change (i_init za) with zi_init.
  assert (LOK : ilay_okA haII (Z_irep.mkIL S A 0 0 0) (iinit_of_wb (orc []) 15)).
  { unfold ilay_okA. iinit_red14A.
    unfold ichunk_ok, istrm_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, sh_apart.
    cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw ii_top haII]. unfold ZA_SEGTOP.
    unfold USTACK_TOP, SEGTOP_A in *.
    split; [repeat split; lia|]. split; [repeat split; lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros NE. exfalso. apply NE. reflexivity. }
  exists (Z_irep.mkIL S A 0 0 0), (iinit_of_wb (orc []) 15). cbn [Z_irep.il_S].
  split; [unfold ichunks; cbn [Z_irep.il_As Z_irep.il_Aw]; replace (is_window_blk (iinit_of_wb (orc []) 15)) with (@None blk) by reflexivity; reflexivity|].
  split; [reflexivity|].
  split.
  { split.
    - (* the stream's private cells: msg NULL, the state, zcalloc / zcfree, opaque 0, data_type 0, adler 1 (wrap 5) *)
      unfold RtIinitJ14_cells.iar_privR14 in HP'. change (RtIinitJ14_cells.iar_wrap14 15) with 5 in HP'.
      change (RtIinitJ14_cells.iar_adler14 5 jad) with (C8 (wz 1)) in HP'.
      pose proof (proj1 (proj1 HP')) as WF. cbn [cells_wf cell_wf] in WF.
      destruct WF as (_ & _ & _ & _ & _ & _ & Ldt & _ & Lrs & _).
      exists (wz 0), jdt, (wz (init_u64 (orc jrs) 0 0)). cbn [Z_irep.il_S].
      unfold izs_priv_cells. cbn [Z_irep.il_S Z_irep.il_As]. rewrite EMSG, EADL.
      eapply (InitMem.rw_cells_recast asegs); [exact HP'| | |].
      + cbn [cells_wf cell_wf]. repeat split; try exact Ldt.
      + cbn [cells_bytes cbytes].
        rewrite (le8_orc jrs 0) by (try rewrite Lrs; lia).
        change (Z.to_nat 0) with 0%nat.
        assert (Ers : sub jrs 0 8 = jrs) by (unfold sub; rewrite skipn_O; apply firstn_all2; rewrite Lrs; lia).
        rewrite Ers. change (imsg_ptr haII MSG_NULL) with 0. change (ii_zcalloc haII) with ZA_ZCALLOC.
        change (ii_zcfree haII) with ZA_ZCFREE. reflexivity.
      + reflexivity.
    - (* the state block, by ZG_iinit_kit 1.4 *)
      apply (iinit_IST14A haII asegs m' S A 0 0 15 []).
      + unfold ist_init14A. unfold RtIinitJ14_cells.ia_cellsA14 in GA. exact GA.
      + unfold ist_init14T. unfold RtIinitJ14_cells.ia_tailA14 in GT. exact GT.
      + exact GZ.
      + exact LOK. }
  split; [exact (IREL_init (orc []))|]. split.
  { unfold ATY. iinit_red14A. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  left; unfold PATIq0. iinit_red14A. split; [right; left; reflexivity|].
  (* wbits = ir2_wb 15 = 15, closed *)
  split; [left; first [ lia | (vm_compute; split; intro HH; discriminate HH) ]|]. split; [reflexivity|].
  split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  intros i Hi. unfold arr_make in Hi. rewrite arr_len_init in Hi. lia.
Qed.
End IINITJD.
