(** * ZL2W.RtU2SpecH — r2 (pc-inflate,           ;                  kfix-red1): with          laid,
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      RtM2DefsJK.rta_uncompress2_specJK (r-cf7,         ) IS the form below, word for word but the cf name
      (cf_u2h = cf_u2), so the bridge to live's OLD spec (16 arguments, r1's [rta_uncompress2_specJKh_of_live]) is
      replaced by [rta_uncompress2_specJKh_iff_ksfix]:         's spec at its 18 arguments <-> this copy.  The
      definitions are r1's, so the readers (RtU2AXJK, RtcU2SpecA, RtcaU2Top) need no edit.  r1's header follows.
    r1: ZL2W.RtU2SpecH — DEV ONLY (pc-inflate,           ;           s2): uncompress2's K spec in g-residue's         
      form (             RtM2DefsJK l.27-37 cf_u2 and l.145-173 rta_uncompress2_specJK: r-cf2's caller-frame fact,
      r-cf7's held slot holding both length cells), until          lands it in RtM2DefsJK.  Retired then: RtU2AXJK /
      RtcU2SpecA cite RtM2DefsJK.rta_uncompress2_specJK at its new binders (renames only), as        's RtC2SpecH.
      [rta_uncompress2_specJKh_of_live] checks the copy is live's spec plus the cf premise and the one held conjunct. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2DefsA GzCallJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2DefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtSymsA.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module DJK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2DefsJK expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation wz := (Z_to_bv 64).

(**         's cf_u2, word for word: the caller is the harness's oneshot call (return        , saved chain [       ]) *)
(*              v6 site, word for word RtM2DefsJK.cf_u2 (symbol + offset) *)
Definition cf_u2h (ra sp s0 : word) (m : mem) : Prop :=
  bv_unsigned ra = symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8b4)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.uw_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) [symaddr (RtSymsA.s_target_run + 0xcc)].

Section U2SpecH.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable glk : Z -> Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable cost_rta_uncompress2_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> ptr -> Z -> Z -> Z -> Z -> Z -> (list Z) -> Z.
Variable need_rta_uncompress2_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> ptr -> Z -> Z -> Z -> Z -> Z -> (list Z) -> Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

Local Notation callkcf CF k k' R := (call_contractJ2c step nexit silent MR RT env frame (glk k R) (glk k' R) CF).

(**          l.145-173, word for word but the cf name *)
Definition rta_uncompress2_specJKh : Prop :=
  forall (kcr rrm : Z) (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z),
  (cost_rta_uncompress2_spec O1 O2 O3 q p k bound n L1 L2 cb) <= kcr ->
  rrm + Z.of_nat (length (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)) + (need_rta_uncompress2_spec O1 O2 O3 q p k bound n L1 L2 cb) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.LIVE_MAX ->
  callkcf cf_u2h kcr (kcr - (cost_rta_uncompress2_spec O1 O2 O3 q p k bound n L1 L2 cb)) rrm (rta_callee_pc RCUncompress2) (cstk RCUncompress2) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (zc_uncompress2 z cb n) [(L1, L1 + 8); (L2, L2 + 8)] (fp_of addr (O1 ++ O2 ++ (p, bound) :: O3))
    (fun _ => O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz L1 /\ a2 = wz (addr p) /\ a3 = wz L2
       /\ rw_cells psegs m L1 [C8 (wz n)] /\ rw_cells psegs m L2 [C8 (wz (Z.of_nat (length cb)))]
       /\ 0 <= L1 /\ 0 <= L2
       /\ L1 mod 8 = 0 /\ L2 mod 8 = 0 /\ client c s sp L1 8 /\ client c s sp L2 8
       /\ bytes_at psegs m (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
       /\ Z.of_nat (length cb) <= bound /\ 0 <= n <= 2 ^ 28 /\ k = (if n =? 0 then 1 else n)
       /\ acc psegs m L1 8 /\ acc psegs m L2 8 /\ acc psegs m (addr q) k /\ acc psegs m (addr p) bound
       /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1) /\ bound <= 2 ^ 30
       /\ (wr_at psegs m (addr q) k /\ (exists bs : list byte, Z.of_nat (length bs) = k /\ bytes_at psegs m (addr q) bs))
       /\ (wr_at psegs m (addr p) bound
           /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs))
       (* r-cf7: the held fake slot, both length cells inside it (the one site's are FR + 448 / FR + 480) *)
       /\ (exists FF, ffr c s FF /\ ffheld c s m FF /\ FF <= L1 /\ L1 + 8 <= FF + 1408
                     /\ FF <= L2 /\ L2 + 8 <= FF + 1408))
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at psegs m' (addr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells psegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells psegs m' L2 [C8 (wz slen)])).
End U2SpecH.

(** r2:         's spec (r-cf7) is this copy, word for word but the cf name; both directions by conversion *)
Lemma rta_uncompress2_specJKh_iff_ksfix : forall step nexit silent MR RT St ptr Cl z addr env frame client cstk glk
    cost need ffr ffheld,
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2DefsJK.rta_uncompress2_specJK step nexit silent MR RT St ptr Cl z addr env frame client cstk glk cost need ffr ffheld <->
  @rta_uncompress2_specJKh step nexit silent MR RT St ptr Cl z addr env frame client cstk glk cost need ffr ffheld.
Proof. intros. split; intros H; exact H. Qed.
