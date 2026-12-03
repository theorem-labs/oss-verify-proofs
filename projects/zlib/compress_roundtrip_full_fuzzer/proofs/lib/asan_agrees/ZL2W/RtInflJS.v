(** * ZL2W.RtInflJS — inflate(strm, fl) on the ASan round-trip image at J, STATEMENT ONLY (g-residue,           ;
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      item (b), the ASan inflate K bridge).  NEW.
    [inflate_JMstmtA]: the model act [zc_icall] of ZL2/RtMSpecA's rzc_specA (iask; when it asks, the window's zalloc and
    the model's pick) refines the machine from inflate's entry (       ) at J, for
    - a stream at [S] whose rep is [isr] (ABSTRACT here; the AX rep of text RtIRepAX) with zlib's blocks [isown];
    - the input [inp] at [P] (or none, at P = 0) and the output room at [Q], each inside a live chunk of [base], the
      runtime's live list being the stream's blocks and [base];
    - pc-inflate's e2 runtime premises (strm_ok, za_env) and e2's chain premise word for word (GzCallCfA.cf_e2's
      text);
    - a credit bound [icost] (ABSTRACT: at the instance, mcost of the largest window plus e2's ZA_INFLATE_COSTG).
    F4 r1 (g-residue           ,           s3, the NEED cure): [icost] is the pre's NEED only; the post charges
    [ichg i inp room fl r] (ABSTRACT: at AX the amended e3's charge, the window only when the call asks, plus the
    call's own work at the bytes it used and wrote), so a run's charges sum to what it spent.  inflJ_post takes fl.
    The post: the register's rc, the stream's public cells moved by the model's [used] / [outb], the rep of the
    model's new state, the stream's 112 bytes, the output bytes at [Q], the live list at the new state's blocks and
    the same [base], e2's runtime clauses, and the K spec's ranges and totals.
    Proved by ZL2W/RtInflJA (over e2 and the item (4) split, IStepE's route (A)); used by ZL2W/RtInflAXJK. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtEnvAX RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2ZDefs RtM2ZDefsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
(* kitfix4 alias stage: Module UW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain expanded *)
(* kitfix4 alias stage: Module RF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF expanded *)
(* kitfix4 alias stage: Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg.
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation wz := (Z_to_bv 64).

(** a block (address, size) as the interval it covers *)
Definition oiv (b : Z * Z) : Z * Z := (fst b, fst b + snd b).

(** inflate's entry on the RT image (RtM2ZDefsA's ZInflate) *)
Definition INFL_ENTRY : Z := RtM2ZDefsA.rta_zcallee_pc RtM2ZDefs.ZInflate.

Section InflJS.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
(** the inflate stream's rep and zlib's blocks of a model stream (ABSTRACT; the AX rep defines them) *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
(** the call's credit bound at (avail_in, avail_out) *)
Variable icost : Z -> Z -> Z.
(** F4 r1: the call's charge, at its inputs and its result (rc, new state, used, written) *)
Variable ichg : RMP.zIS zA -> list Z -> Z -> Z -> Z * RMP.zIS zA * Z * list Z -> Z.

Local Notation ch i := (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (isown i)).

Definition inflJ_post (Σ : rts) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    (S P Q room fl : Z) (base : list (Z * Z)) (i : RMP.zIS zA) (inp : list Z)
  : Z * RMP.zIS zA * Z * list Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState -> rts -> machine_state -> Prop :=
  fun r s' Σ' ms' =>
    let '(rc, i1, used, outb) := r in
    (exists m', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ZI.wint rc) m' ms'
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_after RT Σ' (bv_unsigned sp) lo m m'
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_pres_fp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ) (bv_unsigned sp)
            ([(S, S + 112); (Q, Q + room)] ++ map oiv (ch i)) m m'
       /\ isr i1 m' S
       /\ (exists p1' p2' : list byte,
             rw_cells psegs m' S (ZI.zs_pub (P + used) (rlen inp - used) (RMP.zc_itin zA i1) (Q + rlen outb)
                                            (room - rlen outb) (RMP.zc_itout zA i1) p1' p2'))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])
       /\ bytes_at psegs m' Q (zbytes outb))
    /\ Forall (fun x => 0 <= x < 256) outb
    /\ Permutation (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ') (ch i1 ++ base)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT Σ
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT Σ - ichg i inp room fl r <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT Σ'
    /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ 0 <= used <= rlen inp /\ rlen outb <= room
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> RMP.zc_itin zA i1 = (RMP.zc_itin zA i + used) mod 2 ^ 64)
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> RMP.zc_itout zA i1 = (RMP.zc_itout zA i + rlen outb) mod 2 ^ 64).

Definition inflate_JMstmtA : Prop :=
  forall (fl : Z) (Σ : rts) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (S P Q room : Z) (base : list (Z * Z)) (i : RMP.zIS zA)
         (inp : list Z) (p1 p2 : list byte) (lo : Z) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  0 <= fl <= 6 -> a0 = wz S -> a1 = wz fl -> tp = wz OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.TP_A -> frm0 fc ->
  rw_cells psegs m S (ZI.zs_pub P (rlen inp) (RMP.zc_itin zA i) Q room (RMP.zc_itout zA i) p1 p2) ->
  isr i m S -> Permutation (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) (ch i ++ base) ->
  ZI.strm_ok RT Σ m S -> ZI.za_env RT Σ m sp lo ->
  (exists ras : list Z, In (0x85234 :: bv_unsigned ra :: ras) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES
                        /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.uw_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) ->
  bytes_at psegs m P (zbytes inp) -> Forall (fun x => 0 <= x < 256) inp ->
  (P = 0 /\ inp = [] \/ 0 < P /\ ZI.in_chunk base P (rlen inp)) ->
  wr_at psegs m Q room -> 0 < Q -> ZI.in_chunk base Q room ->
  (Q + room <= P \/ P + rlen inp <= Q) ->
  rlen inp < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)) + 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.LIVE_MAX ->
  icost (rlen inp) room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT Σ ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (RMP.zc_icall zA i inp room fl) s
    (inflJ_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m S P Q room fl base i inp) Σ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz INFL_ENTRY) fc None m (seg_rom psegs)).

End InflJS.
