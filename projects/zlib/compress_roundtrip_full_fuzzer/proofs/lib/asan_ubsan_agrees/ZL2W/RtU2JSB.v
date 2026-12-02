(*                           (B 1.4,           s3: the B uncompress2 family): b7's RtU2JSB (            's cut, below)
   at 1.4: uncompress2_JMstmtF's dest premise is my 1.4 RtU2J0 / RtU2J0B's `in_chunk (rt_live RT Σ) U dlen` (the room
   in a live chunk at every destLen; 1.3.1: `0 < dlen -> In (U, dlen) ..`, the buffer gone). Nothing else changes: the
   costs, u2_room, u2J_postR and every other premise are RtU2J0B 1.4's word for word. *)
(* B statement twin (            ,           ): cut from carry round j3's               md5                                  by                     *)
(** * ZL2W.RtU2JSB - STATEMENT ONLY: uncompress2 at J on the round trip's ASan+UBSan image (RtImageB), at every destLen.
    RtU2J0's [ZHC_U2_COSTn] / [u2_room] / [u2J_postR] / [uncompress2_JMstmtF], word for word after the A -> B names pass
    (          's route: reloc_lits map r5 + names_top_r4 with              ).  RtU2BXJK takes the J statement as a
    Section hypothesis (HU2J), as RtU2AXJK does at A.  The proof of [uncompress2_JMstmtF] at B is NOT here. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim ZApi ZHarness ZHarnessL ZInst ZApiC ZHarnessC ZInstC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [pc-inflate size fit,                  ] the K pre's sizes (dlen <= 2^28 = RT_INPUT_CAP, the source <= 2^30):
   one inflate call's cost grows with them (ZA_INFLATE_COSTG ain aout <= 2 * slen + dlen + 64), in place of c14's
   constant 4 * ZC_MAX + 64; ZHC_U2_COSTn is c14's ZHC_U2_COST at that per-call cost *)
Definition ZA_INFL_COSTn (dlen slen : Z) : Z := 2 * slen + dlen + 64.
Definition ZHC_U2_COSTn (dlen slen : Z) : Z :=
  1 + (ZCA_BLK_COST + 16) + 2 * (ZCA_BLK_COST + ZA_INFL_COSTn dlen slen) + ZA_END_COST.

Section U2Main0.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** the room the run inflates into: 1 at *destLen = 0 (uncompress2's buf), else destLen *)
Definition u2_room (dlen : Z) : Z := if dlen =? 0 then 1 else dlen.
Lemma u2_room_pos : forall dlen, 0 < dlen -> u2_room dlen = dlen.
Proof. intros dlen H. unfold u2_room. destruct (Z.eqb_spec dlen 0); lia. Qed.

(** RtU2J's post (u2J_post) word for word, but its cost at the room *)
Definition u2J_postR (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (U dlen PL PS slen : Z) (uc : list Z) (s : PState)
  : Z * list Z * Z -> PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' =>
    let '(uret, outb, slen') := r in
    (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint uret) m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] m m'
       /\ bytes_at asegs m' U (to_bytes (zstore uc 0 outb)) /\ Prelim.zlength outb <= dlen
       /\ (uret = 0 -> Forall (fun x => 0 <= x < 256) outb)
       /\ (exists v, rw_cells asegs m' PL [C8 v] /\ (uret = 0 -> v = wz (Prelim.zlength outb)))                                       
       /\ rw_cells asegs m' PS [C8 (wz slen')])
    /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_credit RT Σ - ZHC_U2_COSTn (u2_room dlen) slen <= rt_credit RT Σ' /\ ps_so s' = ps_so s.

(** the J statement of uncompress2 at every destLen: RtU2J's uncompress2_JMstmt without its `0 < dlen` premise,
    and with dest's chunk premise as a containing live chunk (in_chunk) [        1.4] *)
Definition uncompress2_JMstmtF : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (U dlen PL C slen PS : Z) (src uc : list Z) (lo : Z) (s : PState),
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS -> tp = wz TP_A -> ra = wz ZHC_UNC_RA ->
  bytes_at asegs m U (to_bytes uc) -> Prelim.zlength uc = dlen -> 0 < U -> in_chunk (rt_live RT Σ) U dlen ->
  zlen_cell RT Σ m PL dlen ->
  bytes_at asegs m C (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> Prelim.zlength src = slen -> 0 < C ->
  in_chunk (rt_live RT Σ) C slen ->
  (C + slen <= U \/ U + dlen <= C) ->
  (* [pc-inflate PS-in-a-frame,                 (a)] sourceLen's cell PS takes PL's frame-slot form (the K site's is the
     held fake slot, below the stack window); c14's stack form was `rw_cells PS .. -> PS mod 8 = 0 -> bv_unsigned sp <= PS
     -> PS + 8 <= USTACK_TOP - 16 -> PS + 8 <= rt_ceil RT Σ` *)
  zlen_cell RT Σ m PS slen -> (PL + 8 <= PS \/ PS + 8 <= PL) ->
  (* [pc-inflate size fit] c14's bounds were zc_bound za (ZC_MAX - 3) *)
  dlen <= 268435456 -> 0 <= slen <= 1073741824 ->
  zhc_env RT Σ m sp lo ZHC_WRAP_STACK ->
  za_chain m sp s0 [ZHC_RET_FUZZ] ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHC_U2_COSTn (u2_room dlen) slen <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState) (RMP.zc_uncompress2 (RMSA.rzc_specA cu u2win) src dlen) s
    (u2J_postR Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m U dlen PL PS slen uc s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_uncompress2 m).
End U2Main0.
