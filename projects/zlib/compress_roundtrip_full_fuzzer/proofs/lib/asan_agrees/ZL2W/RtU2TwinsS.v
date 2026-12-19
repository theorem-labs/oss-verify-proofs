(* r4 (       ,           ,         ; e3 AMEND-6         ,                    ): the inflate charge is the window term alone: ZA_INFLATE_COSTG leaves the pre and the post of statements 2 / 2R / 2I *)
(* ASan 1.4 (       ,                  ,           s4:         carries it; forms agreed with             's Zlib_iface
   1.4 draft 08e0eefe and RT_iface 41b49bd2): (1) inflateInit_JdMstmt asks for NO allocation chain: at 1.4
   inflateInit_ is `j inflateInit2_`, whose ZALLOC (       ) runs with s0 = strm + 80 inside the caller's fake frame,
   so the unwinder stops at once (the trace [       ] is in ALLOC_RAS); (2) inflate's window chain premise is the
   named RT_iface.updw_chw (finite: the 1.3.1 premise without za_chain's ras <> []; wild: uncompress2's stream on the
   fuzzer's real arm) in statements 2, 2R and 2I. Nothing else changes. *)
(** * ZL2W.RtU2TwinsS — the three DEFAULT-ALLOCATOR inflate J twins uncompress2's walk (ZL2W/RtU2J) binds, STATEMENT
      ONLY (       ,           ;                  (i);              proves them).  NEW.
    Each is c14's default-path CPS contract (W5A/A/Zlib_iface.inflateInit_cpsA: zalloc / zfree / opaque = 0;
    W5A/A/Zg_infl_ifaceA.inflate_cpsG; W5A/A/Zc_iendA.inflateEnd_cpsX) at J: the same pre (the ghost's model class is
    JM's), the CPS post as the J post, and the model act chosen as the matching piece of rzc_specA's uncompress2 arm
    (ZL2/RtMSpecA l.286-298), so uncompress2's model step is monad laws only (no junk picks):
      - inflateInit_ : [zcalloc_sA SIZEOF_inflate_state], the state block's gptr;
      - inflate      : [if wants then zcalloc_sA (z_wsize za) else ret None], the window's gptr when this call wants it;
      - inflateEnd   : the window's free, then the state's ([g_free_sA]). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Input Progress Segment Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZHarness ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_ifaceA.
(* [        ASan 1.4] W5A/A/Zc_iendA is no longer Required: no name of it is used here (only comments cite it), and
   its 1.3.1 walk is red at 1.4 *)
(* r2 (            ,       ;               ): statement 2 at the REGION form needs these three *)
From Stdlib Require Import Permutation.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
(* za: Zlib_iface's (the_zapi), as c14's three contracts *)

(* r3 (       ,           s3): the two model names statement 2I's premises read, qualified (no Import) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
(* kitfix4 alias stage: Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst expanded *)
(* kitfix4 alias stage: Module ZIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState expanded *)
(* kitfix4 alias stage: Module ZRS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD expanded *)

Section U2Twins.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable R : zrepsA.

(** 1. inflateInit_ at the default allocator (c14 inflateInit_cpsA, Zlib_iface l.211-229) *)
Definition inflateInit_JdMstmt : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo : Z) (s : PState),
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA InflateState.SIZEOF_inflate_state) s
    (fun r s' Σ' ms' => exists ps, r = Some ps /\ ps_so s' = ps_so s
       /\ (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms'
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
            /\ Progress.start
              (fun i a t o b z => rw_cells asegs m' S (zs_pub i a t o b z p1 p2))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R)
                 S (i_chunks None (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps)) (i_init za)) m' ni ai 0 no ao 0 false)
       /\ rt_live RT Σ' = i_chunks None (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps) ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_IINIT_COST <= rt_credit RT Σ') Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_inflateInit_ m).

(** 2. inflate at the default allocator, the window through zcalloc (c14 inflate_cpsG, Zg_infl_ifaceA l.129-160) *)
Definition inflate_JdMstmt : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : IS za)
         (ain no aout : Z) (p1 p2 : list byte) (lo : Z) (s : PState),
  a0 = wz S -> a1 = wz Z_NO_FLUSH -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->
  bytes_at asegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at asegs m U (to_bytes uc) -> zlength uc = size -> 0 < U -> in_chunk base U size ->
  (U + size <= C \/ C + cl <= U) ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (z_wsize za) <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState)
    (if i_wantsGA comprc is ain aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (z_wsize za) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None) s
    (fun r s' Σ' ms' => exists (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       ps_so s' = ps_so s
       /\ (if i_wantsGA comprc is ain aout w then exists pw, r = Some pw /\ w' = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) else r = None /\ w' = w)
       /\ let '(is', ai', ao', bs, rc) := i_inflate za comprc is ain aout true in
          (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms'
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                 ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
            /\ Segment.pull
              (fun i a t o b z => rw_cells asegs m' S (zs_pub i a t o b z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunks w' As) is') m'
              C ni' ai' U no (zlength bs) ao' (i_total_in za is') (i_total_out za is') rc Z_OK
              (fun xs => bytes_at asegs m' U (to_bytes xs)) zstore uc bs)
          /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
          /\ rt_vsh RT Σ' = rt_vsh RT Σ
          /\ rt_credit RT Σ - (match w with None => mcost (z_wsize za) | Some _ => 0 end)
             <= rt_credit RT Σ') Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).

(** 3. inflateEnd at zcfree (c14 inflateEnd_cpsX, Zc_iendA l.67-83): the window's free, then the state's *)
Definition inflateEnd_JdMstmt : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S : Z) (ps : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (pw : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (base : list (Z * Z)) (is : IS za)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z) (s : PState),
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_iA R m S (i_chunks (option_map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps)) is ->
  rt_live RT Σ = i_chunks (option_map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState)
    (match pw with Some q => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA q) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA ps) | None => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA ps end) s
    (fun _ s' Σ' ms' => ps_so s' = ps_so s
       /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms'
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
            /\ (exists j : list byte, rw_cells asegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j])))
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ') Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflateEnd m).

(** 2R. r2 (            ,                  ;               ): inflate at the default allocator in REGION form, word for
    word             's ZL2W/RtInflJd.inflate_JdStmt (pre, act, post), here over live W5A/A names only so this file
    stays statements-only and clone-free; discharged by             's ZL2W/RtU2TwinsP2.inflate_JdMR from
    RtInflJd.inflate_JdA_c14 / inflate_JdC_c14. *)
Definition inflate_JdMstmtR : Prop :=
  forall (fl : Z) (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z) (s : PState),
  0 <= fl <= 6 ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunksN w As (i_wszA is)) is -> Permutation (rt_live RT Σ) (i_chunksN w As (i_wszA is) ++ base) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q -> in_chunk base Q aout ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState)
    (if i_wantsPA_fl fl inp is aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (i_wszPA fl inp is aout) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None) s
    (fun r s' Σ' ms' => exists (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       ps_so s' = ps_so s
       /\ (if i_wantsPA_fl fl inp is aout w then exists pw, r = Some pw /\ w' = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) else r = None /\ w' = w)
       /\ let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
          (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms'
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                 ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
            /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN w' As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs)
          /\ Permutation (rt_live RT Σ') (i_chunksN w' As (i_wszA is') ++ base) /\ rt_frames RT Σ' = rt_frames RT Σ
          /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
          /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp is aout w then mcost (i_wszPA fl inp is aout) else 0)
             <= rt_credit RT Σ') Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).


(** 2I. r3 (       ,           ;           s3, mmap-port's draft         ): statement 2 with the stream state's INV
    and window bits 15 as premises (the bound hypothesis's binder, RtU2J's u2J_trip_call, supplies them from
    U2I by Zc_u2facts / RtU2Wbits.u2_wbits15) *)
Definition inflate_JdMstmtI : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : IS za)
         (ain no aout : Z) (p1 p2 : list byte) (lo : Z) (s : PState),
  a0 = wz S -> a1 = wz Z_NO_FLUSH -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->
  bytes_at asegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at asegs m U (to_bytes uc) -> zlength uc = size -> 0 < U -> in_chunk base U size ->
  (U + size <= C \/ C + cl <= U) ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (z_wsize za) <= rt_credit RT Σ ->
  (* [        r3,           s3: F2 / F3] the stream state's INV and window bits, last before the JM *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.INV (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.is_wbits (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) = 15 ->
  JM step nexit silent MR RT (St := PState)
    (if i_wantsGA comprc is ain aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (z_wsize za) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None) s
    (fun r s' Σ' ms' => exists (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       ps_so s' = ps_so s
       /\ (if i_wantsGA comprc is ain aout w then exists pw, r = Some pw /\ w' = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) else r = None /\ w' = w)
       /\ let '(is', ai', ao', bs, rc) := i_inflate za comprc is ain aout true in
          (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms'
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                 ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
            /\ Segment.pull
              (fun i a t o b z => rw_cells asegs m' S (zs_pub i a t o b z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunks w' As) is') m'
              C ni' ai' U no (zlength bs) ao' (i_total_in za is') (i_total_out za is') rc Z_OK
              (fun xs => bytes_at asegs m' U (to_bytes xs)) zstore uc bs)
          /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
          /\ rt_vsh RT Σ' = rt_vsh RT Σ
          /\ rt_credit RT Σ - (match w with None => mcost (z_wsize za) | Some _ => 0 end)
             <= rt_credit RT Σ') Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_inflate m).

(** a weakening of statement 2 *)
Lemma inflate_JdMstmtI_of_2 : inflate_JdMstmt -> inflate_JdMstmtI.
Proof.
  intros H. unfold inflate_JdMstmtI. unfold inflate_JdMstmt in H.
  intros * E0 E1 E2 PUB ZR LV SOK ENV CH CBY CF CL C0 CC UBY UL U0 UC UCD. intros.
  eapply H; eassumption.
Qed.
End U2Twins.
