(** * ZL2W.RtIinitJdB — inflateInit_ on the round trip's ASan+UBSan image (RtImageB) at J, at zlib's DEFAULT allocator
      (zcalloc), against the model act [RMSA.zcalloc_sA SIZEOF_inflate_state] of ZL2/RtMSpecA's rzc_specA.
    B 1.4 edition (         ,           ,           s2;             's plan                               over its
              ).  The 1.3.1 text (pc-inflate           ) walked B's 1.3.1 inflateInit_ through W5B/A/Z_iinitA /
    Z_iinitA2; at 1.4 those leave, and this text follows             's ASan 1.4 ZL2W/RtIinitJd.

    1.4 (                                    ): B's inflateInit_ (       ) is its own copy of inflateInit2_ at
    windowBits 15: the same 80-byte frame and 10 saves as inflateInit2_ (IB_InitR's ib_saved), the version and
    stream_size checks, UBSan's strm alignment, msg := NULL, then the DEFAULT arms (zalloc NULL, so S + 64 := zcalloc
           ; opaque := NULL; zfree NULL, so S + 72 := zcfree        ), s4 := strm, and ZALLOC(opaque, 1, 7176) as
    [jalr a3] to zcalloc (ra         = ZA_IINIT_RA), which computes 1 * 7176 and jumps to malloc.          is in B's
    ALLOC_RAS and s0 = S + 80 lies below sp, so malloc is       's plain core [malloc_coreJ]: the section hypothesis is
    MALLC (1.3.1: MALLCH) and the statement drops the 1.3.1 chain premise, as B's W5B/A/Zlib_iface inflateInit_cpsA
    (76007509) does.  After ZALLOC: __asan_memset(A, 0, 7176) (ra        ), strm->state = A, state->strm = strm, mode
    HEAD, then inflateReset2(strm, 15) (       , ra        ) with s4 = strm, s8 = shadow(S + 56); then the Z_OK return.
    The proof:
    - [iidB_w1F]: entry to malloc's entry (through zcalloc), the stream in the held fake frame (as IB_InitRF);
    - malloc by JM_bind on MALLC (the model's a_malloc_k 7176);
    - [iinitd_tail14B]: ZALLOC's return to inflateInit_'s return, a cps stretch: [iidB_w2aF], memset by its V contract
      MSET, [iidB_w2bF], IB_Reset2RF's ir2_wRF and IB_ResetRF's ir_wRF at (zcalloc, zcfree) and windowBits 15
      (          's allocator-pair r2), [iidB_w3F]; the shape of ZL2W/RtIinitJB's iinit_tail14 with inflateInit_'s
      pcs and registers;
    - the post zr_iA: g-residue's W5B/A/ZG_iinit_kit 1.4 [iinit_IST14A] (the state), the stream's private cells from
      RtIinitJ14B_cells' ibr_repR14, ZG/ZTaintI's IREL_init, ty16_init / ty32_init, PATIq0 and bk_ok (B's Z_zriA).
    Not Required any more: W5B/A/Z_iinitA, W5B/A/Z_iinitA2 (           they leave the plan), W5E/MallocCoreJch,
    ZL2W/RtDinitJB. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Progress Private.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtC2KitB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
(* the walk tactics of the init segments: zs (A/ZG_dkit), ck3 / sl / brF (W5B/A/Z_dresetA), as IB_InitRF *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dresetA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset2R.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset2RF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetRF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtIinitJ14B_cells RtIinitJB.
(* the post: the inflate state's representation (as the ASan 1.4 text and the B 1.3.1 one) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_iinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ireset2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_iinit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
(* the slia pin of the B init family's walks (as ZL2W/RtIinitJB           ;        's applier decides) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation bosegs := RtImageB.rtb_psegs.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Module ZIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.

(** B 1.4 inflateInit_'s return addresses: of its memset call and of its inflateReset2 call *)
Definition IIDB_MEMSET_RA : Z := (symaddr (Symbols.AsanUbsan.s_inflateInit_ + 0x14c)%Z).
Definition IIDB_IRESET2_RA : Z := (symaddr (Symbols.AsanUbsan.s_inflateInit_ + 0x1ac)%Z).

(** inflateInit_'s stream as uncompress2 hands it over: zalloc / zfree / opaque NULL *)
Definition iidB_strm0 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].

(** zcalloc's malloc return address (inflateInit_'s ZALLOC return) is an allocation site of B's RT_iface at 1.4 *)
Lemma iidB_raz : In ZA_IINIT_RA ALLOC_RAS.
Proof. unfold ZA_IINIT_RA, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). Qed.

(** inflateInit_'s return (an ib_ret_fc at an fcsr0) as RetF's ret_stF *)
Lemma iidB_ret_stF : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v (fc : fcsr0) m' ms,
  ib_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v (fcv fc) m' ms ->
  ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms.
Proof.
  intros until ms. intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & E).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc. exact E.
Qed.

Section IIDB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (sp lo S Sf : Z) (kf : nat) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 80 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sf <= S /\ S + 112 <= Sf + fs_size kf - 8.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.

(** B 1.4: inflateInit_'s entry to malloc's entry.  The frame (10 saves); version non-NULL and its shadow; stream_size
    112, version[0] '1', strm non-NULL; UBSan: strm aligned; msg := NULL; zalloc NULL, so S + 64 := zcalloc; opaque :=
    NULL (S + 80); zfree NULL, so S + 72 := zcfree; s4 := strm; then ZALLOC(opaque, 1, 7176) is [jalr a3] to zcalloc
    (ra        ; s2 = 7176), which computes 1 * 7176 and jumps to malloc *)
Lemma iidB_w1F : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jmsg jstate : word) (jrest : list byte) (vb : byte) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ) ->
  ro_cells bosegs m (shad A_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  rw_cells bosegs m S (iidB_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  zsh bosegs m S 14 ->
  evt bosegs (fun ms => exists (m1 : mem) (x4 x5 x6 x7 : word),
      ms = MS (mkR (wz ZA_IINIT_RA) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176)
                   (wz ZA_ZCALLOC) x4 x5 x6 x7 (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 80, sp); (S + 48, S + 88)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -80)
      /\ rw_cells bosegs m1 (sp + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_inflateInit_) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros STK CC MI HA LOW ING VB VBOK CELLS ZSH.
  unfold e_inflateInit_, ZA_IINIT_RA, A_ZVERSION, ZA_ZCALLOC, ZA_ZCFREE, e_malloc, ib_saved in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range 146176 ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 80, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 80, sp); (S + 48, S + 88)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold iidB_strm0, zs_pub in CELLS. cbn [app] in CELLS.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame; s4 := -6; version != NULL *)
  zstep. do 10 zstep.
  zstep. zstep. brF.
  (* the shadow base, version[0]'s shadow *)
  zstep. zstep. clear G1. zstep.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bosegs mm (wz (Z.shiftr 146176 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bosegs mm (shad 146176) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia.
  zstep.
  destruct VBOK as [H0 | H1];
    [ rewrite H0; if_false
    | ifT; zstep; change (Z.land 146176 7) with 0; zstep; ifT_s ].
  (* stream_size 112, version[0] '1', strm non-NULL *)
  all: zstep; zstep; try brF.
  all: zstep; zstep; zstep; try brF.
  all: zstep; try brF.
  (* UBSan: strm aligned *)
  all: zstep; zstep; try ubrF.
  (* msg = NULL *)
  all: zstep; ck3; sl; zs.
  (* zalloc NULL: add a1; its shadow; ld; add s0,a0,80;              not taken; its shadow again; zalloc := zcalloc *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; zs.
  (* opaque := NULL (S + 80, its shadow first) *)
  all: ck3; sl; zs.
  (* zfree NULL: add s1; its shadow (s6); ld;              not taken; its shadow again; zfree := zcfree *)
  all: zstep; ck3; sl; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; zs.
  (*        : zalloc's shadow again; s4 := strm; opaque's shadow (s7) *)
  all: zstep; sl.
  all: zstep; ck3; sl.
  (*                                (opaque); s2 := 7176; a1 := 1; a2 := s2; ZALLOC = the indirect call of zcalloc *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  (* zcalloc: mul a0,a2,a1; sll; srl; j malloc *)
  all: zstep; zstep; zstep; zstep.
  all: apply evt_done; exn_5; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|]; split; [exact FR|].
  all: unfold ibr_strm1, zs_pub; cbn [app]; exact CELLS.
Qed.

(** B 1.4: from ZALLOC's return with the block [A] (       ) to __asan_memset(A, 0, 7176): the NULL check, s3 := A,
    the call (return        ).  No store. *)
Lemma iidB_w2aF : forall (Σ : rts RT) (A : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < A -> A + 7176 <= 2 ^ 47 ->
  evt bosegs (fun ms => ms = MS (mkR (wz IIDB_MEMSET_RA) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                                  (wz A) (wz 0) (wz 7176) a3 a4 a5 a6 a7 (wz 7176) (wz A) (wz S) (wz SHB)
                                  (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
                                  t3 t4 t5 t6)
                          F (wz e_asan_memset) fc None m (seg_rom bosegs))
    (MS (mkR (wz ZA_IINIT_RA) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz ZA_IINIT_RA) fc None m (seg_rom bosegs)).
Proof using LO LOS SPH RS RG.
  intros until m. intros A0 AH.
  unfold ZA_IINIT_RA, IIDB_MEMSET_RA, e_asan_memset in *.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  (* beqz a0 (not taken); mv s3,a0; li a1,0; mv a2,s2; jal __asan_memset *)
  zstep; try brF.
  zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** B 1.4: from __asan_memset's return (       ) to inflateReset2's entry (       , return        ): s2 := strm + 56,
    strm->state = A (UBSan: A aligned), a0 := strm, state->strm = strm (A + 0), mode = HEAD (A + 8), a1 := 15,
    jal inflateReset2.  The state is the memset's zeros. *)
Lemma iidB_w2bF : forall (Σ : rts RT) (A : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (jstate : word)
    (jrest : list byte) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (Sf, kf) (rt_frames RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  0 < A -> A mod 8 = 0 -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  rw_cells bosegs m S (ibr_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest) ->
  rw_cells bosegs m A ibr_head_z14 ->
  zsh bosegs m S 14 -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  evt bosegs (fun ms => exists (m1 : mem) (x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x28 x29 x30 x31 : word),
      ms = MS (mkR (wz IIDB_IRESET2_RA) (wz (sp + -80)) gp tp x5 x6 x7 x8 x9 (wz S) (wz 15) x12 x13 x14 x15 x16 x17 x18 x19
                   x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31)
              F (wz IBR_IRESET2_14) fc None m1 (seg_rom bosegs)
      /\ munch [(S + 56, S + 64); (A, A + 168)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1
      /\ rw_cells bosegs m1 S (ibr_strm2 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells bosegs m1 A (ibr_head_1 S))
    (MS (mkR (wz IIDB_MEMSET_RA) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz IIDB_MEMSET_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros MI HA LOW ING INA A0 A8 ALO SA CELLS GA ZSH ASH.
  unfold IIDB_MEMSET_RA, IIDB_IRESET2_RA, IBR_IRESET2_14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 168)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 168)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  unfold ibr_strm1, zs_pub in CELLS. cbn [app] in CELLS.
  unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold ibr_head_z14, RtIinitJ14B_cells.ib_cellsA14 in GA.
  zhide.
  (* s2 := strm + 56; its shadow (s8) *)
  zstep. ck3. sl.
  (* strm->state = state (UBSan: state aligned) *)
  zstep. zs. zstep; try ubrF.
  (* A's shadow; a0 := strm; state->strm = strm *)
  ck3. sl. zstep. zs.
  (* A + 8's shadow; mode = HEAD *)
  zstep. ck3. sl. zstep. zstep. zs.
  (* a1 := 15; jal inflateReset2 *)
  zstep. zstep.
  apply evt_done. exn_23. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold ibr_strm2, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS
         | unfold ibr_head_1, RtIinitJ14B_cells.ib_cellsA14; first [exact GA | close_cells GA]].
Qed.

(** B 1.4: from inflateReset2's return with Z_OK (       ) to inflateInit_'s return: beqz a0 taken (       ); li s4,0;
    mv a0,s4; the 10 restores; add sp,80; ret (IB_InitRF's ii_w3RF at inflateInit_'s pcs) *)
Lemma iidB_w3F : forall (x1 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31 : word)
    (c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bosegs m -> stk bosegs m lo (sp + -80) -> rw_cells bosegs m (sp + -80) (ib_saved c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt bosegs (fun ms => ib_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 s9 s10 s11 (wz 0) fc m ms /\ stk bosegs m lo sp)
    (MS (mkR x1 (wz (sp + -80)) gp tp t0 t1 t2 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 s9 s10 s11
             x28 x29 x30 x31) F (ret_pc (wz IIDB_IRESET2_RA)) fc None m (seg_rom bosegs)).
Proof using LO LOS SPH RS.
  intros until m. intros MI ST FR. unfold IIDB_IRESET2_RA. rewrite (ret_pc_even (symaddr (Symbols.AsanUbsan.s_inflateInit_ + 0x1ac)%Z)) by lia.
  unfold ib_saved in FR.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  zhide.
  (* Z_OK: the branch to [ret = Z_OK] *)
  zstep; try brT.
  zstep. zstep.
  (* the frame popped *)
  do 10 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. split; [unfold ib_ret_fc; exn_15; reflexivity| exact ST].
Qed.
End IIDB.

Section IINITJD.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** 1.4: the plain malloc core (        is in B's ALLOC_RAS); 1.3.1 took the chain core MALLCH *)
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT PRG.ps_so RMSA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RT.
(** memset's contract (B 1.4: USED, inflateInit_'s memset(A, 0, 7176)) *)
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

(** B 1.4: inflateInit_ from ZALLOC's return with the block [A] (       ) to its own return, at the default allocator
    pair (zcalloc, zcfree) and windowBits 15: memset(A, 0, 7176), inflateInit_'s stores, inflateReset2's stores and its
    tail call, inflateReset, the Z_OK return.  Machine only (a cps stretch); ZL2W/RtIinitJB's iinit_tail14 with
    inflateInit_'s pcs and registers (s4 = strm; s8 the caller's).  The post: the return, the runtime facts at the same
    runtime state, the frame of client memory outside the stream and the block (at the caller's sp), the stream's
    public cells, and ibr_repR14 at the default pair. *)
Lemma iinitd_tail14B : forall (Σ1 : rts RT) (PMc : Model -> Prop) (sp_ lo S Sf : Z) (kf : nat) (A : Z)
    (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jstate : word)
    (jrest : list byte) (ni ai ti no ao to : Z) (p1 p2 : list byte) (F2 : bvmap 5 word) (fc : bv 32) (m2 : mem),
  vmgrow_stable PMc -> mat_stable PMc ->
  lo + 224 + RT_STACK <= sp_ -> 0x7fff7f800000 <= lo -> sp_ + 16 <= 2^47 -> sp_ mod 16 = 0 ->
  0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo ->
  Sf <= S /\ S + 112 <= Sf + fs_size kf - 8 ->
  (S + 112 <= shad S \/ shad S + 14 <= S) -> shad S + 14 <= lo ->
  ART RT Σ1 m2 -> mem_inv asegs m2 -> stk asegs m2 lo (sp_ + -80) -> rt_sp0 RT Σ1 - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ1) -> In (A, 7176) (rt_live RT Σ1) -> 0 < A -> A mod 16 = 0 ->
  wr_at asegs m2 A 7176 -> acc asegs m2 A 7176 ->
  rw_cells asegs m2 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs m2 S (ibr_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest) ->
  zsh asegs m2 S 14 ->
  cps asegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz ZA_IINIT_RA) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72))
                                        (wz A) b1 b2 b3 b4 b5 b6 b7 (wz 7176) s3 (wz S) (wz SHB)
                                        (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
                                        u3 u4 u5 u6)
                                    F2 (wz ZA_IINIT_RA) fc None m2 (seg_rom asegs))))
    (fun c => exists (Σ' : rts RT) (Pm : machine_state -> Prop), ASTA RT Σ' PMc Pm c /\ Σ' = Σ1
       /\ forall ms, Pm ms -> exists m' : mem,
            ib_ret_fc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
            /\ ART RT Σ1 m' /\ mem_inv asegs m' /\ wmono asegs m2 m' /\ stk asegs m' lo sp_
            /\ (forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp_ (bv_unsigned a) ->
                  outside [(S, S + 112); (A, A + 7176)] (bv_unsigned a) -> m' a = m2 a)
            /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
            /\ RtIinitJ14B_cells.ibr_repR14 m' S A 15 ZA_ZCALLOC ZA_ZCFREE 0).
Proof using AF MSET.
  intros Σ1 PMc sp_ lo S Sf kf A gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
    jstate jrest ni ai ti no ao to p1 p2 F2 fc m2.
  intros FDO MST LOR G_LOS G_SPH SPA RSx RGx SHF4 SHF3 ART2 MI2 ST2 LOW1 ING1 INA1 A0 A16 WRs ACCs FR2 CELLS2 ZSH2.
  intros T c2 Hc2' Hk.
  assert (WB : ibr_wb_ok 15) by (unfold ibr_wb_ok; lia).
  pose proof (af_live_range RT AF Σ1 m2 A 7176 ART2 INA1) as (_ & AR1 & _).
  pose proof (af_sp0_range RT AF Σ1 m2 ART2) as SP0R. pose proof (af_sp0_win RT AF Σ1 m2 ART2) as SP0W.
  pose proof (af_frames_range RT AF Σ1 m2 Sf kf ART2 ING1) as (Sg0 & SgR & SgI & FRL1). pose proof (FRL1 A 7176 INA1) as DJ. clear FRL1.
  pose proof (af_frames_hi RT AF Σ1 m2 Sf kf ART2 ING1) as FHI.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 Sf kf ART2 ING1) A 7176 INA1) as FSA.
  pose proof (RtIinitJB.ibr_wbits_range 15 WB) as WBR.
  pose proof RSx as (RSa & S8 & RSc & RSd). pose proof RGx as (RG1 & RG2).
  unf. unfold SEGTOP_A in SgI.
  assert (G_LO : lo + 80 <= sp_) by lia.
  pose proof (RtIinitJB.shad_frame_facts S Sf (fs_size kf) lo RG1 RG2 S8 Sg0 FHI ltac:(lia) G_LOS) as (SHF1 & SHF2 & _ & _).
  assert (SHS0 : 0 <= shad S /\ shad S + 14 < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
  assert (RAx : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo) by (split; [lia| split; [exact A8| lia]]).
  assert (SAx : S + 112 <= A \/ A + 7176 <= S) by lia.
  assert (ALO : A + 7176 <= lo) by lia.
  assert (ASHx : A + 7176 <= shad S \/ shad S + 14 <= A) by lia.

  (* ZALLOC's return to memset(A, 0, 7176) (no store) *)
  pose proof (iidB_w2aF RT sp_ lo S Sf kf gp (wz TP_A) G_LO G_LOS G_SPH RSx RGx
                Σ1 A u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s3 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 A0 ltac:(lia)) as W.
  walk_cps W c2 Hc2' Σ1 MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & -> & Hc3'). clear Hc3.

  (* memset(A, 0, 7176): the whole block *)
  eapply (cps_realizes asegs _ _ T c3).
  { apply (MSET Σ1 PMc (wz IIDB_MEMSET_RA) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176)
             b3 b4 b5 b6 b7 (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
             (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 u3 u4 u5 u6
             F2 fc m2 A 7176 (Z_to_bv 8 0) lo FDO MST).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - split; [| split].
      + intros _. split.
        * exact ACCs.
        * left. exists A, 7176. split; [exact INA1| lia].
      + intros i Hi. rewrite EU80. right; right; left. exists A, 7176. split; [exact INA1| lia].
      + exact WRs.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU80. split; [exact ST2|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia. }
  { exact Hc3'. }
  clear Hc3'. intros c4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & Hc4'). clear Hc4.
  destruct RS4 as (g0 & g1 & g2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & g3 & g4 & g5 & g6 & F4 & ->).
  rewrite EU80 in ST4, PRES4.
  rewrite (ret_pc_even IIDB_MEMSET_RA) in Hc4' by (unfold IIDB_MEMSET_RA; solve [lia | reflexivity]).
  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) x /\ ~ (A <= x < A + 7176)) (bv_unsigned a)
                -> m4 a = m2 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (ZSH4 : zsh asegs m4 S 14).
  { apply (zsh_agree asegs m2 m4 S 14 ZSH2). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply PW4.
    unfold wa. rewrite unsigned_lit by lia. cbv beta.
    split; [right; right; right; right; exists Sf, kf; split; [exact ING1| lia]| lia]. }
  assert (FR4 : rw_cells asegs m4 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m2 m4 _ _ FR2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4); [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ib_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (CELLS4 : rw_cells asegs m4 S (ibr_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree asegs m2 m4 _ _ CELLS2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4);
      [lia| unfold ibr_strm1, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ibr_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [right; right; right; left; exists Sf, kf; split; [exact ING1| lia]| lia]. }
  (* the zeroed block, carved: head (A .. A + 168), arrays (A + 168 .. A + 7160), tail (A + 7160 .. A + 7176) *)
  assert (Z4 : rw_cells asegs m4 A [CB (Z.to_nat 7176) (repeat (Z_to_bv 8 0) (Z.to_nat 7176))]).
  { apply RtIinitJB.iar_zeros_CB; [exact BZ4| rewrite Z2Nat.id by lia; exact (wr_at_transport asegs m2 m4 _ _ WRs WM4)]. }
  assert (ZH4 : rw_cells asegs m4 A [CB 168 (repeat (Z_to_bv 8 0) 168)]).
  { pose proof (RtIinitJB.iar_cb_subZ m4 A _ _ 0 168 0 Z4 ltac:(lia) eq_refl) as H. rewrite Z.add_0_r in H.
    rewrite RtIinitJB.iar_sub_repeat in H by lia. exact H. }
  assert (ZM4 : rw_cells asegs m4 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { pose proof (RtIinitJB.iar_cb_subZ m4 A _ _ 168 (Z.to_nat 6992) 168 Z4 ltac:(lia) eq_refl) as H.
    rewrite RtIinitJB.iar_sub_repeat in H by lia. exact H. }
  assert (ZT4 : rw_cells asegs m4 (A + 7160) [CB 16 (repeat (Z_to_bv 8 0) 16)]).
  { pose proof (RtIinitJB.iar_cb_subZ m4 A _ _ (Z.to_nat 7160) 16 7160 Z4 ltac:(lia) eq_refl) as H.
    rewrite RtIinitJB.iar_sub_repeat in H by lia. exact H. }
  clear Z4 BZ4.
  pose proof (RtIinitJB.ibr_head_z_of m4 A ZH4) as GA4. clear ZH4.
  pose proof (RtIinitJB.ibr_tail_z_of m4 A ZT4) as TL4. clear ZT4.
  clear FR2 CELLS2 PW4.

  (* memset's return to the call of inflateReset2 *)
  pose proof (iidB_w2bF RT AF sp_ lo S Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH RSx RGx SHF4 SHF3
                Σ1 A g0 g1 g2 (wz A) f1 f2 f3 f4 f5 f6 f7 s8 s9 s10 s11 g3 g4 g5 g6 jstate jrest F4 fc m4
                MI4 ART4 LOW1 ING1 INA1 A0 A8 ALO SAx CELLS4 GA4 ZSH4 ASHx) as W.
  walk_cps W c4 Hc4' Σ1 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (m5 & r5 & r6 & r7 & r8 & r9 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21
                                                 & r22 & r23 & r24 & r28 & r29 & r30 & r31 & -> & MU5 & WM5 & MI5 & CELLS5 & GA5) & Hc5').
  clear Hc5 CELLS4 GA4.
  assert (WC5 : wclient [(S + 56, S + 64); (A, A + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5 WC5) as ART5.
  assert (ZSH5 : zsh asegs m5 S 14).
  { apply (zsh_munch asegs _ m4 m5 S 14 ZSH4 MU5). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  pose proof (stk_wmono' m4 m5 _ _ ST4 WM5) as ST5.
  assert (FR5 : rw_cells asegs m5 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL5 : rw_cells asegs m5 (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (rw_cells_agree asegs m4 m5 _ _ TL4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add]; lia
          | unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM5 : rw_cells asegs m5 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m4 m5 _ _ ZM4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  clear FR4 TL4 ZM4.
  unfold ibr_head_1 in GA5.

  (* inflateReset2(strm, 15): its frame below inflateInit_'s, to its tail call of inflateReset *)
  assert (LOr2 : lo + 80 <= sp_ + -80) by lia.
  assert (SPHr : sp_ + -80 + 16 <= 2^47) by lia.
  pose proof (ir2_wRF RT AF (sp_ + -80) lo S A Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 jrest LOr2 G_LOS SPHr RSx RGx SHF4 SHF3 RAx SAx ASHx
                Σ1 15 ZA_ZCALLOC ZA_ZCFREE (wz IIDB_IRESET2_RA) r5 r6 r7 r8 r9 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 s9 s10 s11 r28 r29 r30 r31
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                F4 fc m5 ibr_zpair_zc WB ST5 (af_client_consts RT AF Σ1 m5 ART5) MI5 ART5 LOW1 ING1 INA1 CELLS5 GA5 ZSH5) as W.
  walk_cps W c5 Hc5' Σ1 MST. intros c6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & (m6 & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & -> & MU6 & WM6 & MI6 & ST6
                                                 & CELLS6 & GA6) & Hc6').
  clear Hc6 CELLS5 GA5.
  assert (WC6 : wclient [(sp_ + -80 - 80, sp_ + -80); (A, A + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m5 m6 _ lo ART5 LOW1 MU6 WM6 WC6) as ART6.
  assert (ZSH6 : zsh asegs m6 S 14).
  { apply (zsh_munch asegs _ m5 m6 S 14 ZSH5 MU6). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  assert (FR6 : rw_cells asegs m6 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m5 m6 _ _ FR5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL6 : rw_cells asegs m6 (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (rw_cells_agree asegs m5 m6 _ _ TL5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add]; lia
          | unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM6 : rw_cells asegs m6 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m5 m6 _ _ ZM5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  clear FR5 TL5 ZM5.
  (* the stream's last 24 bytes cut 4 / 4 / 8 / 8 (1.4's inflateResetKeep stores data_type, 4 bytes) *)
  unfold ibr_strm2 in CELLS6.
  change (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest])
    with (zs_pub ni ai ti no ao to p1 p2 ++ ([C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)] ++ [CB 24 jrest])) in CELLS6.
  rewrite app_assoc in CELLS6.
  destruct (ibr_split24_4488 m6 S _ jrest CELLS6) as (jdt0 & jdt & jad & jrs & CELLS6s). clear CELLS6.
  rewrite <- app_assoc in CELLS6s. cbn [app] in CELLS6s.
  assert (CELLS6' : rw_cells asegs m6 S (ibr_strm3_14 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 A jdt0 jdt jad jrs)) by (unfold ibr_strm3_14; exact CELLS6s).
  clear CELLS6s.

  (* inflateReset(strm), tail-called with inflateInit_'s sp - 80 and ra =        , to its return *)
  assert (LOr : lo + 144 <= sp_ + -80) by lia.
  pose proof (ir_wRF RT AF (sp_ + -80) lo S A Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 LOr G_LOS SPHr RSx RGx SHF4 SHF3 RAx SAx ASHx
                Σ1 (ibr_wrap 15) (ibr_wbits 15) ZA_ZCALLOC ZA_ZCFREE (wz IIDB_IRESET2_RA) y5 y6 y7 r8 r9 (wz (ibr_wbits 15)) y12 y13 y14 y15 y16 y17
                r18 r19 r20 r21 r22 r23 r24 s9 s10 s11 r28 r29 r30 r31
                jdt0 jdt jad jrs (repeat (Z_to_bv 8 0) 4)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) F4 fc m6 ibr_zpair_zc (RtIinitJB.ibr_wrap_cases 15 WB) WBR
                ST6 (af_client_consts RT AF Σ1 m6 ART6) MI6 ART6 LOW1 ING1 INA1 CELLS6' GA6 TL6 ZSH6) as W.
  walk_cps W c6 Hc6' Σ1 MST. intros c7 Hc7. clear Hc6'.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & CELLS7 & GA7 & TL7) & Hc7'). clear Hc7.
  destruct RS7 as (z0 & z1 & z2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & z3 & z4 & z5 & z6 & F7 & ->).
  assert (WC7 : wclient [(sp_ + -80 - 144, sp_ + -80); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING1| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m6 m7 _ lo ART6 LOW1 MU7 WM7 WC7) as ART7.
  assert (FR7 : rw_cells asegs m7 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m6 m7 _ _ FR6). apply (agree_iv_of_munch _ m6 m7 _ _ MU7);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM7 : rw_cells asegs m7 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m6 m7 _ _ ZM6). apply (agree_iv_of_munch _ m6 m7 _ _ MU7);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  clear FR6 ZM6 TL6 GA6.

  (* inflateReset's return (to        ) to inflateInit_'s *)
  pose proof (iidB_w3F sp_ lo S gp (wz TP_A) G_LO G_LOS G_SPH RSx (wz IIDB_IRESET2_RA) z0 z1 z2 r8 r9 d1 d2 d3 d4 d5 d6 d7 r18 r19 r20 r21 r22
                r23 r24 s9 s10 s11 z3 z4 z5 z6 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F7 fc m7 MI7 ST7 FR7) as W.
  walk_cps W c7 Hc7' Σ1 MST. intros c8 Hc8. clear Hc7'.

  apply Hk. exists Σ1. eexists. split; [exact Hc8|]. split; [reflexivity|].
  intros ms (RS8 & ST8).
  exists m7. split; [exact RS8|].
  split; [exact ART7|]. split; [exact MI7|].
  split; [exact (wmono_trans _ _ _ _ WM4 (wmono_trans _ _ _ _ WM5 (wmono_trans _ _ _ _ WM6 WM7)))|].
  split; [exact ST8|].
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoS & HoA & _).
    pose proof (aclient_low RT AF Σ1 m2 sp_ lo (bv_unsigned a) ART2 LOW1 Ha) as AL.
    assert (Ha2 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) (bv_unsigned a)).
    { apply (aclient_mono (rt_live RT Σ1) (rt_frames RT Σ1) sp_); [exact Ha| intros e He; exact He| intros e He; exact He| lia]. }
    rewrite (MU7 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU6 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    apply (PRES4 a Ha2). lia. }
  unfold ibr_strm4_14 in CELLS7. apply rw_cells_app in CELLS7 as [PUB7 PRIV7].
  split; [exact PUB7|].
  unfold RtIinitJ14B_cells.ibr_repR14, RtIinitJ14B_cells.ibr_stateR14. split; [split; [| split]|].
  - change (RtIinitJ14B_cells.ibr_wrap14 15) with (ibr_wrap 15). change (RtIinitJ14B_cells.ibr_wbits14 15) with (ibr_wbits 15).
    exact GA7.
  - exact ZM7.
  - exact TL7.
  - exists jdt, jad, jrs. cbn [cells_size csize Nat.add zs_pub app] in PRIV7. unfold RtIinitJ14B_cells.ibr_privR14.
    change (RtIinitJ14B_cells.ibr_wrap14 15) with (ibr_wrap 15). unfold RtIinitJ14B_cells.ibr_adler14.
    unfold ibr_adler in PRIV7. exact PRIV7.
Qed.

Definition iinitJd_post (R : zrepsA) (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (S ni ai no ao : Z) (p1 p2 : list byte) (s : PRG.PState)
  : option RMSp.gptr -> PRG.PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => exists As : Z,
    r = Some (RMSA.bA As, As)
    /\ (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms'
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Progress.start
              (fun i a t o b z => rw_cells asegs m' S (zs_pub i a t o b z p1 p2))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R)
                 S (i_chunks None As) (i_init za)) m' ni ai 0 no ao 0 false)
    /\ rt_live RT Σ' = i_chunks None As ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_IINIT_COST <= rt_credit RT Σ'
    /\ PRG.ps_so s' = PRG.ps_so s.

(** 1.4: inflateInit_cpsA's pre (B's Zlib_iface 76007509: no chain premise) without the CPS class *)
Definition inflateInit_JdStmt (R : zrepsA) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo : Z) (s : PRG.PState),
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PRG.PState) (RMSA.zcalloc_sA ZIS.SIZEOF_inflate_state) s
    (iinitJd_post R Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S ni ai no ao p1 p2 s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_inflateInit_ m).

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
  assert (G_SHI : 0x5ff000 <= S) by lia.
  assert (G_LO : lo + 80 <= sp_) by lia.
  assert (G_LOR : lo + 224 + RT_STACK <= sp_) by (unfold RT_STACK; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by (unfold ZA_SEGTOP; lia).
  assert (RGx : f <= S /\ S + 112 <= f + fs_size k - 8) by lia.
  pose proof (RtIinitJB.shad_frame_facts S f (fs_size k) lo Hf1 Hf2 S8 Sg0 FHI ltac:(lia) G_LOS) as (SHF1 & SHF2 & SHF3 & SHF4).
  assert (SHS0 : 0 <= shad S /\ shad S + 14 < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (ZSH0 : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  (* version[0]'s shadow byte: B RT_iface's ACC_LITS row 27, (       , 4) *)
  pose proof (af_acc_lits RT AF Σ m ART0) as LITS. do 27 (apply Forall_inv_tail in LITS). apply Forall_inv in LITS. cbn [fst snd] in LITS.
  destruct (LITS 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear LITS.
  assert (VB : ro_cells asegs m (shad A_ZVERSION) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (HV8 : A_ZVERSION mod 8 = 0) by reflexivity.
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (change 146176 with A_ZVERSION in VBOK; unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).

  (* entry to malloc's entry through zcalloc *)
  pose proof (iidB_w1F RT AF sp_ lo S f k gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH RSx RGx SHF4 SHF3
                Σ ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jmsg jstate jrest vb F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INf VB VBOK' CELLS0 ZSH0) as W.
  rewrite <- ESP in W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms1 (m1 & x4 & x5 & x6 & x7 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1). clear VB VBSH VBOK VBOK'.
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (WC1 : wclient [(sp_ - 80, sp_); (S + 48, S + 88)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. split; [exact INf| lia]. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (ZSH1 : zsh asegs m1 S 14).
  { apply (zsh_munch asegs _ m m1 S 14 ZSH0 MU1). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  assert (EIS : z_isize za = 7176) by reflexivity.

  (* malloc(7176) at J: the model's a_malloc_k *)
  unfold RMSA.zcalloc_sA, RMSA.g_malloc_sA. change ZIS.SIZEOF_inflate_state with 7176.
  eapply (JM_bind step nexit silent MR RT).
  { apply (MALLC Σ (wz ZA_IINIT_RA) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176)
             (wz 1) (wz 7176) (wz ZA_ZCALLOC) x4 x5 x6 x7 (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
             (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st 7176 lo).
    - lia.
    - reflexivity.
    - reflexivity.
    - lia.
    - unfold ZA_IINIT_COST in CRED. rewrite EIS in CRED. lia.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU80. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - unfold unwind_ok. rewrite EU80. rewrite (unsigned_lit ZA_IINIT_RA) by (unfold ZA_IINIT_RA; lia).
      split; [exact iidB_raz| left; rewrite unsigned_lit by lia; lia]. }
  intros A st2 Σ1 ms2 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WRs & ACCs & LV1 & FRS1 & SP1 & VSH1 & CR1 & A0 & A16 & AT & SO1).
  cbv beta.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU80 in ST2, PRES2. rewrite (ret_pc_even ZA_IINIT_RA) by (unfold ZA_IINIT_RA; solve [lia | reflexivity]).
  (* the rest is machine only: a cps contract, the model's act then its final return [Some (bA A, A)] *)
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.JM_cpsV2P step nexit silent MR RT MR_mat MR_P) with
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
  { intros a Ha. apply (RtIinitJB.ii_fresh_nclient RT AF Σ1 m2 A 7176 (rt_live RT Σ) sp_ a ART2 LV1 ltac:(lia)). rewrite FRS1. exact Ha. }
  assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x) -> agree_on P m1 m2)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
  assert (FR2 : rw_cells asegs m2 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. unfold ib_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP. lia. }
  assert (CELLS2 : rw_cells asegs m2 S (ibr_strm1 ZA_ZCALLOC ZA_ZCFREE ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ CELLS1). apply KEEP2. intros x Hx. unfold ibr_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; right; left. exists f, k. split; [exact INf| lia]. }
  clear KEEP2 FR1 CELLS1.
  assert (ZSH2 : zsh asegs m2 S 14).
  { apply (zsh_agree asegs m1 m2 S 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply PRES2.
    unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf| lia]. }

  (* the rest of inflateInit_: iinitd_tail14B at (zcalloc, zcfree), windowBits 15 *)
  eapply cps_conseq.
  { exact (iinitd_tail14B Σ1 PMc sp_ lo S f k A gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jstate jrest ni ai ti no ao to p1 p2 F2 fc m2
             FDO MST G_LOR G_LOS G_SPH SPA RSx RGx SHF4 SHF3 ART2 MI2 ST2 LOW1 ING1 INA1 A0 A16 WRs ACCs FR2 CELLS2 ZSH2). }
  { intros c0 H0. exact H0. }
  intros c (Σ' & Pm & HA & -> & HP). exists Σ1, Pm. split; [exact HA|]. split; [reflexivity|].
  intros ms Pms. destruct (HP ms Pms) as (m' & RET & ART' & MI' & WM' & ST' & PRT & PUB' & REP').
  exists m'. split; [rewrite ESP; change (wint Z_OK) with (wz 0); exact (iidB_ret_stF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc _ _ RET)|].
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

  (* the representation: B's Z_zriA.zr_iA at the fresh state of windowBits 15 *)
  rewrite RD. destruct REP' as ((GA & GZ & GT) & (jdt & jad & jrs & HP')).
  destruct Z_iinit.zi_init_z as (EMSG & EADL & _ & _).
  change (i_init za) with zi_init.
  assert (LOK : ilay_okA haII (Z_irep.mkIL S A 0 0 0) (iinit_of_wb (orc []) 15)).
  { unfold ilay_okA. iinit_red14A.
    unfold ichunk_ok, istrm_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, sh_apart.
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
      unfold RtIinitJ14B_cells.ibr_privR14 in HP'. change (RtIinitJ14B_cells.ibr_wrap14 15) with 5 in HP'.
      change (RtIinitJ14B_cells.ibr_adler14 5 jad) with (C8 (wz 1)) in HP'.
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
      + unfold ist_init14A. unfold RtIinitJ14B_cells.ib_cellsA14 in GA. exact GA.
      + unfold ist_init14T. unfold RtIinitJ14B_cells.ib_tailA14 in GT. exact GT.
      + exact GZ.
      + exact LOK. }
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.IREL_init (orc []))|]. split.
  { unfold ATY. iinit_red14A. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  (* B's Z_zriA.PATIq = W5N Z_irep.PATIq /\ bk_ok *)
  apply PATIq_intro; [| unfold bk_ok, bkmax; iinit_red14A; cbn; lia].
  left; unfold PATIq0. iinit_red14A. split; [right; left; reflexivity|].
  (* wbits = ir2_wb 15 = 15, closed *)
  split; [left; first [ lia | (vm_compute; split; intro HH; discriminate HH) ]|]. split; [reflexivity|].
  split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  intros i Hi. unfold arr_make in Hi. rewrite arr_len_init in Hi. lia.
Qed.
End IINITJD.
