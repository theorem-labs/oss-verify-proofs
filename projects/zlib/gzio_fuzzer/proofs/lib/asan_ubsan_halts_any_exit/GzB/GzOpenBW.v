(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA GzSzA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gz_open's open: the path at the flags its mode gives (musl's open adds O_LARGEFILE), if the mode is one gz_open
    opens with.  1.4 (Gz/GzLib.gz_open, O4): reading refuses only 'T' (direct 1), writing refuses 'G' (direct -1),
    and 'N' adds O_NONBLOCK to the flags. *)
Definition go_node (path mode : list Z) : option node :=
  match parse_mode mode mode0 with
  | None => None
  | Some pm =>
      if (pm_mode pm =? GZ_NONE) || ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1))
         || (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)) then None
      else Some (open_node (bytes_of path)
                   (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) O_LARGEFILE))
  end.

(** The bits gzopen reads at its entry config: one when its open may refuse at the entry model. *)
Definition go_bits (path mode : list Z) (cf : config) : nat :=
  match go_node path mode with
  | Some n => if fs_refusable n (cfg_model cf) then 1%nat else 0%nat
  | None => 0%nat
  end.

Section OpenAW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (pc_of stack_of : gz_fn -> Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The return address of gz_open's first malloc (0x873c8 on the issued link, 0x87514 on the patched one).  gz_open
    makes that call before it saves s0, so malloc's unwinder walks gzopen's caller's frame chain from there. *)
Definition GOA_RA1 : Z := 0x879a4.

(** GzB/GzContractsBW's [call_contract_AW] with two more premises after [pre]: the entry's s0 is above sp, and the frame chain at the entry, from
    that s0, matches a trace of the runtime's site table that starts at [ra1]. *)
Definition call_contract_AWe {A : Type} (kf : config -> nat) (ra1 : Z) (pc stk : Z) (fk : nat) (cr : Z) (lv : nat)
    (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  envA Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  bv_unsigned sp < bv_unsigned s0 ->
  (exists ras, In (ra1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  implMAWk bsegs nstep obsF (kf cf) act s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r))
    cf.

(** gzopen(path, mode) in the word form.  The path is at most 15 bytes in a fake frame of the caller, 8-aligned
    (so musl's strlen's last aligned word lies in that frame, as mkstemp's template in HarnessBridgeW's
    [mkstemp_stmtMW]); the mode is above sp (gz_open reads it byte by byte). *)
Definition gzopen_stmtAW : Prop :=
  forall (path mode : list Z) (P Mo fP : Z) (kP : nat),
  zlen path < 16 -> zlen mode < 2 ^ 20 ->
  call_contract_AWe (go_bits path mode) GOA_RA1 (pc_of FGzopen) (stack_of FGzopen) (fk_of FGzopen) (cr_of FGzopen)
    (lv_of FGzopen) (owned None) (gzopen gops path mode) ERRNO_IV [] (fun r => owned r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz P /\ a1 = wz Mo
       /\ cstr bsegs m P path /\ client c s sp P 16
       /\ In (fP, kP) (cl_frames c) /\ fP <= P /\ P + 16 <= fP + fs_size kP - 8 /\ P mod 8 = 0
       /\ IcptSnB.str_slackA m P path
       /\ cstr bsegs m Mo mode /\ bv_unsigned sp <= Mo
       /\ (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) /\ (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]))
    (fun _ _ _ _ => [(P, zlen path + 1); (Mo, zlen mode + 1)])
    (fun r s' m' a0' =>
       (exists file, gzf s' m' file r /\ a0' = wz file) /\ open_ok r /\ mode_ok r /\ api_ok r
       /\ (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v])
       /\ sz_ok r /\ pot_fresh r).

End OpenAW.
