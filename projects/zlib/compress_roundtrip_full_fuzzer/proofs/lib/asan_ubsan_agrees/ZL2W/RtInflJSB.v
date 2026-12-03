(*               (          ): ZL2W/RtInflJSB.v from ZL2W/RtInflJS.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtInflJSB — inflate(strm, fl) on the ASan round-trip image at J, STATEMENT ONLY (g-residue,           ;
      item (b), the ASan inflate K bridge).  NEW.
    [inflate_JMstmtA]: the model act [zc_icall] of ZL2/RtMSpecA's rzc_specA (iask; when it asks, the window's zalloc and
    the model's pick) refines the machine from inflate's entry (       ) at J, for
    - a stream at [S] whose rep is [isr] (ABSTRACT here; the AX rep of text RtIRepAX) with zlib's blocks [isown];
    - the input [inp] at [P] (or none, at P = 0) and the output room at [Q], each inside a live chunk of [base], the
      runtime's live list being the stream's blocks and [base];
    - pc-inflate's e2 runtime premises (strm_ok, za_env) and e2's chain premise word for word (GzCallCfB.cf_e2's
      text);
    - a credit bound [icost] (ABSTRACT: at the instance, mcost of the largest window plus e2's ZA_INFLATE_COSTG).
    F4 r1 (g-residue           ,           s3, the NEED cure): [icost] is the pre's NEED only; the post charges
    [ichg i inp room fl r] (ABSTRACT: at AX the amended e3's charge, the window only when the call asks, plus the
    call's own work at the bytes it used and wrote), so a run's charges sum to what it spent.  inflJ_post takes fl.
    The post: the register's rc, the stream's public cells moved by the model's [used] / [outb], the rep of the
    model's new state, the stream's 112 bytes, the output bytes at [Q], the live list at the new state's blocks and
    the same [base], e2's runtime clauses, and the K spec's ranges and totals.
    Proved by ZL2W/RtInflJA (over e2 and the item (4) split, IStepE's route (A)); used by ZL2W/RtInflBXJK. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtEnvBX RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2ZDefs RtM2ZDefsB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Import ListNotations.
Local Open Scope Z_scope.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module UW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Module RF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

(** a block (address, size) as the interval it covers *)
Definition oiv (b : Z * Z) : Z * Z := (fst b, fst b + snd b).

(** inflate's entry on the RT image (RtM2ZDefsB's ZInflate) *)
Definition INFL_ENTRY : Z := RtM2ZDefsB.rta_zcallee_pc RtM2ZDefs.ZInflate.

Section InflJS.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
Local Notation rts := (RI.rts RT).
(** the inflate stream's rep and zlib's blocks of a model stream (ABSTRACT; the AX rep defines them) *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMSp.gptr * Z).
(** the call's credit bound at (avail_in, avail_out) *)
Variable icost : Z -> Z -> Z.
(** F4 r1: the call's charge, at its inputs and its result (rc, new state, used, written) *)
Variable ichg : RMP.zIS zA -> list Z -> Z -> Z -> Z * RMP.zIS zA * Z * list Z -> Z.

Local Notation ch i := (map (oblk RMSp.gaddr) (isown i)).

Definition inflJ_post (Σ : rts) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    (S P Q room fl : Z) (base : list (Z * Z)) (i : RMP.zIS zA) (inp : list Z)
  : Z * RMP.zIS zA * Z * list Z -> PRG.PState -> rts -> machine_state -> Prop :=
  fun r s' Σ' ms' =>
    let '(rc, i1, used, outb) := r in
    (exists m', RF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ZI.wint rc) m' ms'
       /\ RI.rt_after RT Σ' (bv_unsigned sp) lo m m'
       /\ RI.rt_pres_fp (RI.rt_live RT Σ) (RI.rt_frames RT Σ) (bv_unsigned sp)
            ([(S, S + 112); (Q, Q + room)] ++ map oiv (ch i)) m m'
       /\ isr i1 m' S
       /\ (exists p1' p2' : list byte,
             rw_cells psegs m' S (ZI.zs_pub (P + used) (rlen inp - used) (RMP.zc_itin zA i1) (Q + rlen outb)
                                            (room - rlen outb) (RMP.zc_itout zA i1) p1' p2'))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])
       /\ bytes_at psegs m' Q (zbytes outb))
    /\ Forall (fun x => 0 <= x < 256) outb
    /\ Permutation (RI.rt_live RT Σ') (ch i1 ++ base)
    /\ RI.rt_frames RT Σ' = RI.rt_frames RT Σ /\ RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ /\ RI.rt_vsh RT Σ' = RI.rt_vsh RT Σ
    /\ RI.rt_credit RT Σ - ichg i inp room fl r <= RI.rt_credit RT Σ'
    /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ 0 <= used <= rlen inp /\ rlen outb <= room
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> RMP.zc_itin zA i1 = (RMP.zc_itin zA i + used) mod 2 ^ 64)
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> RMP.zc_itout zA i1 = (RMP.zc_itout zA i + rlen outb) mod 2 ^ 64).

Definition inflate_JMstmtA : Prop :=
  forall (fl : Z) (Σ : rts) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (S P Q room : Z) (base : list (Z * Z)) (i : RMP.zIS zA)
         (inp : list Z) (p1 p2 : list byte) (lo : Z) (s : PRG.PState),
  0 <= fl <= 6 -> a0 = wz S -> a1 = wz fl -> tp = wz DDF.TP_A -> frm0 fc ->
  rw_cells psegs m S (ZI.zs_pub P (rlen inp) (RMP.zc_itin zA i) Q room (RMP.zc_itout zA i) p1 p2) ->
  isr i m S -> Permutation (RI.rt_live RT Σ) (ch i ++ base) ->
  ZI.strm_ok RT Σ m S -> ZI.za_env RT Σ m sp lo ->
  (exists ras : list Z, In (0x85474 :: bv_unsigned ra :: ras) RI.SITE_TRACES
                        /\ UW.uw_chain RI.USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) ->
  bytes_at psegs m P (zbytes inp) -> Forall (fun x => 0 <= x < 256) inp ->
  (P = 0 /\ inp = [] \/ 0 < P /\ ZI.in_chunk base P (rlen inp)) ->
  wr_at psegs m Q room -> 0 < Q -> ZI.in_chunk base Q room ->
  (Q + room <= P \/ P + rlen inp <= Q) ->
  rlen inp < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length (RI.rt_live RT Σ)) + 1 <= RI.LIVE_MAX ->
  icost (rlen inp) room <= RI.rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PRG.PState) (RMP.zc_icall zA i inp room fl) s
    (inflJ_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q room fl base i inp) Σ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz INFL_ENTRY) fc None m (seg_rom psegs)).

End InflJS.
