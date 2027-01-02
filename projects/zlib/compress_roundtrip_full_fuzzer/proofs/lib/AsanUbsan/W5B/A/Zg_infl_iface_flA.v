(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5B/A/Zg_infl_iface_flA.v from W5A/A/Zg_infl_iface_flA.v, stage md5                                  *)
(** * W5B.A.Zg_infl_iface_flA — the WIDENED round-trip inflate contract on the ASan image: inflate(strm, fl) at any
      flush 0..6 and any stream setting (pc-inflate,           , route W;           s1: "freeze the widened top
      statement first, so the three layers prove against one text")

    Zg_infl_ifaceA.inflate_cpsG fixes a1 = Z_NO_FLUSH and the window chunk at the API's z_wsize (32768). The round
    trip drives inflate at st_flush 0..6 (ZL2/RtMProg l.201, iflush_ok) after inflateInit2 at any iset_ok windowBits
    (l.286). This text states the same contract with
      - the flush [fl], 0 <= fl <= 6, passed in a1, and the API's inflate and window ask AT [fl] (zi_inflate_flA /
        zi_wantsG_flA, the A twins of live W5N/P/Zr_infl_fl's zi_inflate_fl / zi_wantsG_fl, word for word);
      - the window chunk at the STREAM's window size 2 ^ wbits (i_wszA; the plain twin                  ), before the
        call at the stream's, after it at the result's (i_wszG_flA: at the header window 0 the zlib header sets wbits
        during the call, and the grant follows), and the window credit at the granted size.
    The stream representation [zr_iA R] stays abstract (any [R : zrepsA]); the closed instance picks the widened
    rep. Everything else is inflate_cpsG's text. At fl = Z_NO_FLUSH and wbits 15 every new name is the old one
    (zi_inflate_flA_0, zi_wantsG_flA_0, i_chunksN_ZI). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** ** The API at a flush (W5N/P/Zr_infl_fl's definitions, word for word) *)
Definition zi_inflate_flA (fl : Z) (c : list Z) (x : istream) (ain aout : Z) (ok : bool) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcall c x ain aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc fl in
  (mkIZ s' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr).

Definition zi_wantsG_flA (fl : Z) (c : list Z) (x : istream) (ain aout : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcall c x ain aout) fl).

Lemma zi_inflate_flA_0 : zi_inflate_flA Z_NO_FLUSH = zi_inflate.
Proof. reflexivity. Qed.
Lemma zi_wantsG_flA_0 : zi_wantsG_flA Z_NO_FLUSH = Zg_zlib_iface.zi_wantsG.
Proof. reflexivity. Qed.

(** ** The window at the stream's size *)
Definition i_wszA (x : istream) : Z := 2 ^ is_wbits (iz_s x).
Definition i_wszG_flA (fl : Z) (comprc : list Z) (x : istream) (ain aout : Z) : Z :=
  i_wszA (fst (fst (fst (fst (zi_inflate_flA fl comprc x ain aout true))))).

Definition i_chunksN (w : option Z) (As n : Z) : list (Z * Z) :=
  match w with Some Aw => [(Aw, n)] | None => [] end ++ [(As, z_isize za)].

Lemma i_chunksN_ZI : forall w As, i_chunksN w As (z_wsize za) = i_chunks w As.
Proof. reflexivity. Qed.

Definition i_wantsGA_fl (fl : Z) (comprc : list Z) (is : IS za) (ain aout : Z) (w : option Z) : bool :=
  zi_wantsG_flA fl comprc is ain aout && match w with None => true | Some _ => false end.

Section Stmts.
Variable RT : rt_sig.

Section Api.
Variable R : zrepsA.

(** inflate(strm, fl) on the round trip's stream, 0 <= fl <= 6, at any setting the stream's state carries *)
Definition inflate_cpsG_fl : Prop :=
  forall (fl : Z) (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : IS za)
         (ain no aout : Z) (p1 p2 : list byte) (lo : Z),
  0 <= fl <= 6 ->
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunksN w As (i_wszA is)) is -> rt_live RT Σ = i_chunksN w As (i_wszA is) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_UPDW_RA :: bv_unsigned ra :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  bytes_at asegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at asegs m U (to_bytes uc) -> zlength uc = size -> 0 < U -> in_chunk base U size ->
  (U + size <= C \/ C + cl <= U) ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  let wants := i_wantsGA_fl fl comprc is ain aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszG_flA fl comprc is ain aout) + ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := zi_inflate_flA fl comprc is ain aout true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (U + no + zlength bs) ao' (i_total_out za is') p1' p2')
         /\ (rc = Z_OK -> ni' = C + i_total_in za is')
         /\ zr_iA R m' S (i_chunksN w' As (i_wszA is')) is'
         /\ bytes_at asegs m' U (to_bytes (zstore uc no bs))) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (i_wszG_flA fl comprc is ain aout) else 0) - ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ').
End Api.
End Stmts.

(** ** r3 (pc-inflate           , g-residue        lens 3): the REGION form, the A twin of live                  's
    inflate_stmtGR_PM in the A shape above. The streaming round trip hands inflate a piece of its reused buffer at
    next_in, with total_in counted across pieces, so the input is the bytes [inp] at next_in [P] (inside a live chunk,
    or P = 0 with no input), the output room is the bytes [old] at next_out [Q] (inside a live chunk), and the totals
    are any 64-bit values. The model call is mkZCall inp aout (the stream z state), as W5N/P/Zr_infl_rg zi_zcallP.
    The C form above (inflate_cpsG_fl) is the same contract at the harness one-buffer shape. *)
Definition zi_zcallPA (inp : list Z) (x : istream) (aout : Z) : ZCall := mkZCall inp aout (iz_z x).

Definition zi_inflatePA (fl : Z) (inp : list Z) (x : istream) (aout : Z) (ok : bool) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcallPA inp x aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc fl in
  (mkIZ s' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr).

Definition zi_wantsPA (fl : Z) (inp : list Z) (x : istream) (aout : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcallPA inp x aout) fl).

Definition i_wszPA (fl : Z) (inp : list Z) (x : istream) (aout : Z) : Z :=
  i_wszA (fst (fst (fst (fst (zi_inflatePA fl inp x aout true))))).

Definition i_wantsPA_fl (fl : Z) (inp : list Z) (is : IS za) (aout : Z) (w : option Z) : bool :=
  zi_wantsPA fl inp is aout && match w with None => true | Some _ => false end.

Section StmtsRg.
Variable RT : rt_sig.

Section ApiRg.
Variable R : zrepsA.

(** inflate(strm, fl), 0 <= fl <= 6, in REGION form, at any 64-bit totals *)
Definition inflate_cpsG_rg : Prop :=
  forall (fl : Z) (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z),
  0 <= fl <= 6 ->
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunksN w As (i_wszA is)) is -> rt_live RT Σ = i_chunksN w As (i_wszA is) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_UPDW_RA :: bv_unsigned ra :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q -> in_chunk base Q aout ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  let wants := i_wantsPA_fl fl inp is aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) + ZA_INFLATE_COSTG (zlength inp) aout <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (Q + zlength bs) ao' (i_total_out za is') p1' p2')
         /\ ni' = P + (zlength inp - ai')
         /\ zr_iA R m' S (i_chunksN w' As (i_wszA is')) is'
         /\ bytes_at asegs m' Q (to_bytes (zstore old 0 bs))) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (i_wszPA fl inp is aout) else 0) - ZA_INFLATE_COSTG (zlength inp) aout <= rt_credit RT Σ').
End ApiRg.
End StmtsRg.
