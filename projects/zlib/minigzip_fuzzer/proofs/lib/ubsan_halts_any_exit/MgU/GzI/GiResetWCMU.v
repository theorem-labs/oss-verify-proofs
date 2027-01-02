(** * MgU.GzI.GiResetWCMU — inflateReset's call contract on gzio_fuzzer's plain 1.4 image at the cell level (H1d D2p, plain;
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    [MgU/GzI/GiResetWCMU, zlib 1.4:        2026-11-12.  GzI/GiResetWC (union u5's 1.4 text) ported to minigzip's UBSan
     image MU by                       , the rules of        's                      (psegs -> usegs, MU's
     pcs and addresses, the image bound 0x42000, the MU stream relation GzI/IInstRU / IInstRUi for
     IInstRS / IInstRSi); hand edits for UBSan's checks are marked (* MU: *).]
             , 2026-11-02, for 1.3.1; restated for zlib 1.4 by unit-d, 2026-11-07)

    [gir_call]: inflateReset ([GzI.GiResetWMU.gir_reset]) as a [call_contract] for any model action [gret gops x] (the
    machine run does not depend on it; R0's [ireset_spec] takes [x := gi_reset gops i]).  At 1.4 inflateReset makes a
    32-byte frame, so the contract's stack budget is at least 32 ([STK_RESET]) and the free stack it writes is the
    caller's to give ([L_stk] / [L_sep]; the kept intervals [Kx] miss it, [kx_off]).  Every other write lands in the
    z_stream's 16 .. 104 and the state's first 168 bytes and its sane / back word, which the caller owns, so [env]
    and the caller's frame survive by [law_own_write], and what the caller keeps ([Kx], apart from those) is
    unchanged.  The pre and post are [gir_reset]'s cells; a full representation of the state reads them out of its
    relation (H1d's D4).  [gir_W] lists the written ranges exactly, so a caller can keep every other byte of the
    stream's private part and of the block (D1p at the full relation). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiResetWMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require IBridgeMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ResetW.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable reset_stack : Z.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_own : law_own_write usegs addr env frame.
(** 1.4: inflateReset's frame *)
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_RESET : 32 <= reset_stack.

(** What inflateReset writes, besides its frame. *)
Definition gir_W (S As : Z) : list (Z * Z) :=
  [(S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 92); (S + 96, S + 104); (As + 8, As + 36);
   (As + 48, As + 64); (As + 72, As + 84); (As + 96, As + 108); (As + 120, As + 136);
   (As + 160, As + 168); (As + 7160, As + 7168)].

Lemma gir_call : forall {A : Type} (x : A) (O : list (ptr * Z)) (S As mode wrap rwrap wb za zf : Z)
    (vti vto vmsg vdt vad vlast v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 : word) (Kx : list (Z * Z)),
  owned_in addr O (gir_W S As) -> owned_in addr O [(S, S + 112)] -> owned_in addr O [(As, As + 7176)] ->
  disj_all (gir_W S As) Kx ->
  0 < S -> 0 < As -> (S + 112 <= As \/ As + 7176 <= S) ->
  0 < za < 2^63 -> 0 < zf < 2^63 -> 16180 <= mode <= 16211 -> 0 <= wrap < 2^31 -> 0 <= rwrap < 2^31 -> 0 <= wb < 2^31 ->
  S mod 8 = 0 -> As mod 8 = 0 -> (* MU: UBSan's alignment traps *)
  call_contract usegs env frame GI_INFLATERESET reset_stack O (gret gops x) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S
       /\ rw_cells usegs m (S + 16) [C8 vti]
       /\ rw_cells usegs m (S + 40) [C8 vto; C8 vmsg; C8 (wz As); C8 (wz za); C8 (wz zf)]
       /\ rw_cells usegs m (S + 88) [C4 vdt]
       /\ rw_cells usegs m (S + 96) [C8 vad]
       /\ rw_cells usegs m As (gir_head_pre S mode wrap rwrap vlast v24 v32)
       /\ rw_cells usegs m (As + 48) (gir_mid_pre wb v48 v56 v72 v80)
       /\ rw_cells usegs m (As + 96) [C8 v96; C4 v104] /\ rw_cells usegs m (As + 120) [C8 v120; C8 v128]
       /\ rw_cells usegs m (As + 160) [C8 v160] /\ rw_cells usegs m (As + 7160) [C8 v7160]
       /\ kx_off addr O sp Kx)
    (fun _ _ m' a0' =>
       a0' = wz 0
       /\ rw_cells usegs m' (S + 16) [C8 (wz 0)]
       /\ rw_cells usegs m' (S + 40) [C8 (wz 0); C8 (wz 0); C8 (wz As); C8 (wz za); C8 (wz zf)]
       /\ rw_cells usegs m' (S + 88) [C4 (wz 0)]
       /\ (rwrap = 0 -> rw_cells usegs m' (S + 96) [C8 vad])
       /\ (rwrap <> 0 -> rw_cells usegs m' (S + 96) [C8 (wz (Z.land rwrap 1))])
       /\ rw_cells usegs m' As (gir_head_post S rwrap)
       /\ rw_cells usegs m' (As + 48) (gir_mid_post wb)
       /\ rw_cells usegs m' (As + 96) [C8 (wz 0); C4 (wz 0)]
       /\ rw_cells usegs m' (As + 120) [C8 (wz (As + 1384)); C8 (wz (As + 1384))]
       /\ rw_cells usegs m' (As + 160) [C8 (wz (As + 1384))]
       /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321)]).
Proof.
  unfold call_contract.
  intros A x O S As mode wrap rwrap wb za zf vti vto vmsg vdt vad vlast v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 Kx
         OWN OWS OWA DJ SP0 As0 SA ZA0 ZF0 RM WR RW WB S8 A8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (-> & ZT & ZQ & ZD & ZA & GA & GM & G96 & G120 & G160 & GT & KO) LOSP SP16 FRM.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  destruct (IBridgeMU.ib_owned_bounds addr env L_heap L_img _ _ _ _ _ _ _ _ _ ENV OWS) as [_ SLO].
  destruct (IBridgeMU.ib_owned_bounds addr env L_heap L_img _ _ _ _ _ _ _ _ _ ENV OWA) as [_ ALO].
  rewrite gret_mret. apply implM_ret.
  eapply evt_mono; [exact (gir_reset S As mode wrap rwrap wb za zf lo vti vto vmsg vdt vad vlast v24 v32 v48 v56 v72 v80 v96 v104
                             v120 v128 v160 v7160 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 F fc m STK ltac:(lia) LOI ZT ZQ ZD ZA GA GM G96 G120 G160 GT SP0 SLO ltac:(lia) As0 ALO SA
                             ZA0 ZF0 RM WR RW WB S8 A8 MI)|]. (* MU: S8 A8 *)
  intros ms' (y0 & y1 & y2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & STK' & POST).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros z [H1 Hz]. pose proof (IBridgeMU.ib_outside_owned addr O _ z OWN Hz) as HW.
    unfold gir_W in HW. cbn [outside] in HW |- *. tauto. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUo WM MI') as [ENV' FR'].
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (IBridgeMU.ib_kx_stack addr env L_sep _ _ _ _ _ _ _ Kx ENV KO).
  unfold gz_post. exists y0, y1, y2, (wz 0), c1, c2, c3, c4, c5, c6, c7, y3, y4, y5, y6, F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact ENV'|]. split; [exact FR'|].
  split; [exact (GzCall.disj_all_keeps usegs _ Kx m m' MU WM (IBridgeMU.ib_disj_cons _ _ _ DJs DJ))|].
  cbv beta. split; [reflexivity| exact POST].
Qed.

End ResetW.
