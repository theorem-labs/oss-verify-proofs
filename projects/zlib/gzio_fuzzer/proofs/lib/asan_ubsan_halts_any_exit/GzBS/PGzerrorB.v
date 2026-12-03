(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA ChkPass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** An inline 4-byte check passes on an addressable cell, aligned or not (GzA.ChkPass's [acc_pass] needs
    alignment): either the first byte's granule is fully addressable, or the four bytes end inside it. *)
Lemma acc_pass4u : forall (m : mem) a, 0 <= a -> acc bsegs m a 4 ->
  exists b, bytes_at bsegs m (shad a) [b] /\ (bv_unsigned b = 0 \/ (a mod 8 + 3 < bv_unsigned b /\ bv_unsigned b < 8)).
Proof.
  intros m a Ha Hacc.
  destruct (Hacc 0 ltac:(lia)) as (b0 & B0 & S0). rewrite Z.add_0_r in B0.
  exists b0. split; [exact B0|].
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hr.
  destruct (Z_lt_le_dec (a mod 8 + 3) 8) as [Hlt|Hge].
  - destruct (granule a 3 Ha ltac:(lia) Hlt) as (Ed & Em).
    destruct (Hacc 3 ltac:(lia)) as (b1 & B1 & S1).
    assert (Es : shad (a + 3) = shad a) by (unfold shad; rewrite Ed; reflexivity).
    rewrite Es in B1. pose proof (bytes_at_one_det bsegs m _ _ _ B0 B1) as <-.
    unfold sh_ok in S1. rewrite Em in S1. destruct S1 as [S1|(S1 & S2)]; [left; exact S1| right; split; lia].
  - destruct (granule a (7 - a mod 8) Ha ltac:(lia) ltac:(lia)) as (Ed & Em).
    destruct (Hacc (7 - a mod 8) ltac:(lia)) as (b1 & B1 & S1).
    assert (Es : shad (a + (7 - a mod 8)) = shad a) by (unfold shad; rewrite Ed; reflexivity).
    rewrite Es in B1. pose proof (bytes_at_one_det bsegs m _ _ _ B0 B1) as <-.
    unfold sh_ok in S1. rewrite Em in S1. left. destruct S1 as [S1|(S1 & S2)]; [exact S1| lia].
Qed.

(** lb of a small shadow byte. *)
Lemma sxb_u : forall b : byte, bv_unsigned b < 128 -> bv_unsigned (sxb b) = bv_unsigned b.
Proof.
  intros b Hb. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  unfold sxb, bv_signed. rewrite bv_swrap_small.
  - apply unsigned_lit. lia.
  - unfold bv_half_modulus, bv_modulus. cbn. lia.
Qed.

Lemma sxb_eq : forall b : byte, bv_unsigned b < 128 -> sxb b = Z_to_bv 64 (bv_unsigned b).
Proof.
  intros b Hb. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  unfold sxb, bv_signed. rewrite bv_swrap_small; [reflexivity|]. unfold bv_half_modulus, bv_modulus. cbn. lia.
Qed.

(** A signed test of two small non-negative words. *)
Lemma lts_small : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed, !bv_swrap_small; [reflexivity| |].
  all: unfold bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 64 / 2) with (2 ^ 63); lia.
Qed.

(** gzerror's two strings in the ASan image's rodata: "out of memory" (.str.1) and "" (.str.2). *)
Lemma er_oom : forall m, mem_inv bsegs m -> bytes_at bsegs m 0x21200 (gz_bytes (msg_out_of_memory ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Lemma er_empty : forall m, mem_inv bsegs m -> bytes_at bsegs m 0x21220 (gz_bytes ([] ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Section Gzerror.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzerror = 0x8925c.
Hypothesis Hstk16 : 16 <= stack_of FGzerror.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr0 : 0 <= cr_of FGzerror.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation atf := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzerror's result predicate ([gzerror_stmtA]'s, word for word). *)
Definition er_R (f : option G) (file E : Z) : option (list Z) * option Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' =>
       gzf s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells bsegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells bsegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => exists P, a0' = wz P /\ bytes_at bsegs m' P (gz_bytes (bs ++ [0]))
          end.

Definition er_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file E : Z) (r : option (list Z) * option Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               c s m lo (if E =? 0 then [] else [(E, E + 4)]) [] (fun _ => owned f) (er_R f file E) r s' ms'
             /\ rt_after_f RT Σ (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogues (0x88bfc, 0x88c2c, 0x88c3c): ra back, the frame popped, the return. *)
Lemma er_exit : forall (f : option G) (file E : Z) (r : option (list Z) * option Z) (Σ : rts RT) (pc : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (junk : list byte),
  pc = 0x89308 \/ pc = 0x89348 \/ pc = 0x89318 ->
  env_A addr env cl_live cl_frames RT Σ c s m2 (owned f) sp tp lo ->
  frame c s s m m2 sp (if E =? 0 then [] else [(E, E + 4)]) ->
  rw_cells bsegs m2 (bv_unsigned sp + -16) [CB 8 junk; C8 ra] ->
  ART RT Σ m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -16) ->
  er_R f file E r s m2 a0 ->
  frm0 fc -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (er_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file E r s)
    (MS (mkR r0 (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m2 (seg_rom bsegs)).
Proof.
  intros f file E r Σ pc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m m2 lo r0 t0 t1 t2 a0 a1 a2 a3 a4 a5
         a6 a7 t3 t4 t5 t6 F fc junk Hpcs Henv2 Hfr FR HART Hmi Hstk HR Hfc Hlo Hsp63.
  pose proof Hstk as (Hlo0 & _ & _).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 16) with 16 in Hsfr. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  destruct Hpcs as [-> | [-> | ->]].
  all: zstep. all: zstep. all: zstep.
  all: unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  all: apply evt_done; split.
  all: try (unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
            split; [exact Kenv2|]; split; [exact Hfr|]; split; [apply keeps_nil| exact KR]).
  all: split; [exact KART|]; split; [exact Hmi|].
  all: apply (stk_merge bsegs m2 lo (bv_unsigned sp + -16) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** From 0x88bd8 (errnum written, or NULL): err re-read; "out of memory" for Z_MEM_ERROR, else msg or "". *)
Lemma er_tail : forall (g : G) (E : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 a1 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (junk : list byte),
  env_A addr env cl_live cl_frames RT Σ c s m2 (owned (Some g)) sp tp lo ->
  frame c s s m m2 sp (if E =? 0 then [] else [(E, E + 4)]) ->
  rw_cells bsegs m2 (bv_unsigned sp + -16) [CB 8 junk; C8 ra] ->
  ART RT Σ m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -16) ->
  gzf s m2 (addr (g_self g)) (Some g) ->
  (E <> 0 -> rw_cells bsegs m2 E [C4 (gzw (g_err g))]) ->
  frm0 fc -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (er_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) E
               (Some (if g_err g =? Z_MEM_ERROR then msg_out_of_memory
                      else match g_msg g with None => [] | Some (_, m0) => m0 end), Some (g_err g)) s)
    (MS (mkR r0 (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1
             (wz (addr (g_self g) + 120)) (wz 2147450880) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x892e4) fc None m2 (seg_rom bsegs)).
Proof.
  intros g E Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m m2 lo r0 t0 t1 t2 a1 a4 a5 a6 a7 t3 t4 t5 t6
         F fc junk Henv Hfr FR HART Hmi Hstk Hf HEc Hfc Hlo Hsp63.
  pose proof Henv as [_ [_ [Hlive _]]].
  pose proof Hf as Hf1. destruct Hf1 as [[_ Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m2 _ _ HART Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m2 _ _ HART Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (addr (g_self g) + 120). rd Hacc m2 (addr (g_self g) + 128).
  hb (addr (g_self g) + 120). hb (addr (g_self g) + 128).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ Hfr) as Kfr. clear Hfr.
  pose proof (keep_intro _ HEc) as KEc. clear HEc.
  pose proof (keep_intro _ HART) as KART. clear HART.
  (* the check on err passes; err *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. brf K2.
  - (* not Z_MEM_ERROR: msg, or "" *)
    assert (Ee : g_err g =? Z_MEM_ERROR = false).
    { apply Z.eqb_neq. unfold Z_MEM_ERROR. intros Ee. apply K2. rewrite Ee. reflexivity. }
    rewrite Ee.
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    unfold msg_addr in Hhead.
    destruct (g_msg g) as [[p bs]|] eqn:Emsg.
    + pose proof (msg_addr_pos addr dblocks iblocks g p bs Hrng Emsg) as Hpp.
      zstep. zstep. br K4.
      unfold keep in Kf, Kenv, Kfr, KEc, KART.
      eapply (er_exit (Some g) (addr (g_self g)) E _ Σ 0x89308).
      all: first [ left; reflexivity | exact Kenv | exact Kfr | exact FR | exact KART | exact Hmi | exact Hstk
                 | exact Hfc | lia | idtac ].
      split; [exact Kf|]. split; [exact KEc|]. exists (addr p). split; [reflexivity|].
      exact (gzf_msg_bytes addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m2 _ g p bs Kf Emsg).
    + zstep. zstep. first [if_lit | br K4].
      zstep. zstep.
      unfold keep in Kf, Kenv, Kfr, KEc, KART.
      eapply (er_exit (Some g) (addr (g_self g)) E _ Σ 0x89348).
      all: first [ right; left; reflexivity | exact Kenv | exact Kfr | exact FR | exact KART | exact Hmi | exact Hstk
                 | exact Hfc | lia | idtac ].
      split; [exact Kf|]. split; [exact KEc|]. exists 0x21220. split; [reflexivity| exact (er_empty m2 Hmi)].
  - (* Z_MEM_ERROR: "out of memory" *)
    assert (E4 : g_err g = -4)
      by first [ lia | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ].
    replace (g_err g =? Z_MEM_ERROR) with true by (symmetry; apply Z.eqb_eq; exact E4).
    zstep. zstep.
    unfold keep in Kf, Kenv, Kfr, KEc, KART.
    eapply (er_exit (Some g) (addr (g_self g)) E _ Σ 0x89308).
    all: first [ left; reflexivity | exact Kenv | exact Kfr | exact FR | exact KART | exact Hmi | exact Hstk
               | exact Hfc | lia | idtac ].
    split; [exact Kf|]. split; [exact KEc|]. exists 0x21200. split; [reflexivity| exact (er_oom m2 Hmi)].
Qed.

(** gzerror, from its entry to the return. *)
Lemma gzerror_w : forall (f : option G) (file E : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  atf f file s m a0 ->
  (E <> 0 -> client c s sp E 4 /\ E mod 4 = 0 /\ exists v, rw_cells bsegs m E [C4 v]) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (if E =? 0 then [] else [(E, 4)]) ->
  lo <= bv_unsigned sp - stack_of FGzerror -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  evt bsegs (er_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file E (gzerror f) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (wz E) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x8925c m).
Proof.
  intros f file E ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] HE HBs Hlo Hfc HART Hcall Hapi.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof CLAWS as (_ & _ & Lcstk).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_win RT AF Σ m HART) as Hwin.
  subst a0. unfold entry_st.
  (* B twin: errnum's 4-alignment (the UBSan arm's), kept apart *)
  assert (HE4 : E <> 0 -> E mod 4 = 0) by (intros HE0; exact (proj1 (proj2 (HE HE0)))).
  (* the caller's errnum cell, when there is one *)
  assert (HE' : E <> 0 -> client c s sp E 4 /\ (exists v, rw_cells bsegs m E [C4 v])
                          /\ acc bsegs m E 4 /\ rng_class RT Σ E 4 /\ (E + 4 <= lo \/ bv_unsigned sp <= E)).
  { intros HE0. destruct (HE HE0) as [Hc [_ Hv]]. replace (E =? 0) with false in HBs by (symmetry; apply Z.eqb_neq; exact HE0).
    inversion HBs as [|? ? HB0 _]. cbv beta iota in HB0. destruct (HB0 ltac:(lia)) as [Ha Hr].
    split; [exact Hc|]. split; [exact Hv|]. split; [exact Ha|]. split; [exact Hr|].
    exact (Lcstk c s m _ sp tp lo E 4 Henv0 Hc). }
  clear HE HBs.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv0) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ HE') as KE. clear HE'.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kf, Kenv, KART, KE.
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -16) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (Lown c s m mf (owned f) sp tp lo Kenv) as [Henv1 Hfr1].
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  { exact WM. }
  { assumption. }
  assert (Hstk0 : stk bsegs mf lo (bv_unsigned sp + -16)) by exact Hst. clear Hst.
  assert (HenvA1 : env_A addr env cl_live cl_frames RT Σ c s mf (owned f) sp tp lo).
  { split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]. }
  (* the errnum cell and its shadow at mf *)
  assert (KE1 : E <> 0 -> client c s sp E 4 /\ (exists v, rw_cells bsegs mf E [C4 v])
                           /\ acc bsegs mf E 4 /\ (E + 4 <= lo \/ bv_unsigned sp <= E) /\ 0 < E /\ E + 4 <= USTACK_TOP).
  { intros HE0. destruct (KE HE0) as (Hc & (v & Hv) & Ha & Hr & Hd). split; [exact Hc|].
    split; [exists v; eapply (rw_cells_transport bsegs _ m mf); [exact Hv| exact MU| exact WM|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I]|].
    destruct (rng_top RT AF Σ m E 4 KART Hr) as [HE1 HE2].
    split; [exact (acc_push RT AF Σ m mf E 4 (bv_unsigned sp + -16) (bv_unsigned sp) KART Ha MU ltac:(lia) HE2
                     ltac:(lia))|].
    split; [exact Hd| split; [exact HE1| exact HE2]]. }
  clear KE.
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  assert (HX0 : forall m', frame c s s mf m' sp [] -> frame c s s m m' sp (if E =? 0 then [] else [(E, E + 4)])).
  { intros m' Hfr'. exact (Lmono c s s m m' sp sp [] _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfr') ltac:(lia) (fun x _ => I)). }
  destruct f as [g|].
  2:{ (* NULL: NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit.
    eapply (er_exit None 0 E (None, None) Σ 0x89308).
    - left; reflexivity.
    - exact HenvA1.
    - exact (HX0 mf (Lrefl c s mf sp [])).
    - exact FR.
    - exact HART0.
    - assumption.
    - exact Hstk0.
    - split; [split; [reflexivity| intros g E0; discriminate E0]|].
      split; [intros HE0; destruct (KE1 HE0) as (_ & Hv & _); exact Hv| reflexivity].
    - exact Hfc.
    - lia.
    - unfold USTACK_TOP in Htop; lia. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc mf (addr (g_self g) + 24). rd Hacc mf (addr (g_self g) + 120). rd Hacc mf (addr (g_self g) + 128).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 128).
  assert (Hmp : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63)
    by (intros p bs Em; exact (msg_addr_pos addr dblocks iblocks g p bs Hrng Em)).
  (* beqz a0: a handle; the shadow base; the check on mode passes; the mode *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  2: (zstep; zstep; zstep; brf K3).
  (* neither reading nor writing: NULL *)
  2: { assert (Hrw : not_rw g = true).
       { unfold not_rw. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq.
         - unfold GZ_READ. intros Ee. apply K3. rewrite Ee. reflexivity.
         - unfold GZ_WRITE. intros Ee. apply K2. rewrite Ee. reflexivity. }
       replace (gzerror (Some g)) with (@None (list Z), @None Z) by (unfold gzerror; rewrite Hrw; reflexivity).
       zstep.
       eapply (er_exit (Some g) (addr (g_self g)) E (None, None) Σ 0x89318).
       - right; right; reflexivity.
       - exact HenvA1.
       - exact (HX0 mf (Lrefl c s mf sp [])).
       - exact FR.
       - exact HART0.
       - assumption.
       - exact Hstk0.
       - split; [exact Hf0|].
         split; [intros HE0; destruct (KE1 HE0) as (_ & Hv & _); exact Hv| reflexivity].
       - exact Hfc.
       - lia.
       - unfold USTACK_TOP in Htop; lia. }
  all: lazymatch goal with
       | K : _ = _ |- _ => apply mod64_int_eq_l in K; [|lia|lia]
       end.
  all: assert (Hrw : not_rw g = false) by (unfold not_rw; first [rewrite K2 | rewrite K3]; reflexivity).
  all: replace (gzerror (Some g)) with
         (Some (if g_err g =? Z_MEM_ERROR then msg_out_of_memory
                else match g_msg g with None => [] | Some (_, m0) => m0 end), Some (g_err g))
         by (unfold gzerror; rewrite Hrw; reflexivity).
  (* add a2,a0,116; beqz a1: no errnum, or the store into it *)
  all: zstep.
  all: destruct (Z.eq_dec E 0) as [HE0|HE0].
  1, 3: subst E; zstep; if_lit;
        eapply (er_tail g 0 Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m mf lo);
        first [ exact HenvA1 | exact (HX0 mf (Lrefl c s mf sp [])) | exact FR | exact HART0 | assumption | exact Hstk0
              | exact Hf0 | (intros C; exfalso; exact (C eq_refl)) | lia | (unfold USTACK_TOP in Htop; lia) ].
  all: destruct (KE1 HE0) as (Hclient & (v & HEc) & HaccE & HEd & HE1 & HE2); unfold USTACK_TOP in HE2.
  all: zstep; br KE.
  (* B twin: B 0x892f4..0x892f8, the UBSan alignment arm of errnum (and a4,a1,3; bnez a4 -> unimp) *)
  all: pose proof (HE4 HE0) as HE4a.
  all: zstep; zstep; brf KA3; try (exfalso; rewrite land3_mod in KA3; clear - KA3 HE4a; lia).
  (* the check on err passes *)
  all: zstep; zstep; zstep; zstep; first [if_lit | br K5].
  (* the check on *errnum passes (fast, or the slow path's room test) *)
  all: destruct (acc_pass4u mf E ltac:(lia) HaccE) as (bE & HbE & HbC).
  all: assert (HbE' : bytes_at bsegs mf (E ≫ 3 + 2147450880) [bE])
         by (unfold shad, SHB in HbE; rewrite Z.shiftr_div_pow2 by lia; exact HbE).
  all: pose proof (bv_unsigned_in_range 8 bE) as Rb; unfold bv_modulus in Rb; cbn in Rb.
  all: assert (Hb8 : bv_unsigned bE < 8) by (destruct HbC as [HbC|[HbC1 HbC2]]; lia).
  all: pose proof (bytes_at_ov_read bsegs mf _ _ 0 1 HbE' ltac:(cbn; lia)) as RDE; rewrite Z.add_0_r in RDE; cbn [firstn skipn] in RDE.
  all: clear MU WM; pose proof (munch_refl [(E, E + 4)] mf) as MUE; pose proof (wmono_refl bsegs mf) as WME.
  all: zstep; zstep; zstep.
  all: zstep; rewrite sx32_wz by lia.
  all: zstep; brf K6.
  all: rewrite sxb_u in K6 by lia.
  (* the slow path (0x88c84): the cell ends inside its granule, back to the store *)
  all: lazymatch goal with
       | |- evt _ _ (MS _ _ (wz 562068) _ _ _ _) =>
           assert (Hroom : E mod 8 + 3 < bv_unsigned bE)
             by (destruct HbC as [HbC|[HbC1 HbC2]]; [contradiction| exact HbC1]);
           assert (Hland : Z.land E 7 = E mod 8)
             by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
           pose proof (Z.mod_pos_bound E 8 ltac:(lia)) as HEm;
           zstep; zstep; zstep;
           rewrite Hland, (sxb_eq bE) by lia; rewrite (lts_small (E mod 8 + 3) (bv_unsigned bE)) by lia;
           replace (E mod 8 + 3 <? bv_unsigned bE) with true by (symmetry; apply Z.ltb_lt; lia); cbv iota
       | _ => idtac
       end.
  (* 0x88bd4: the store into *errnum; ART again (the cell is client memory), then the tail *)
  all: zstep.
  all: lazymatch goal with MU : munch [(_, _)] ?mA ?m2, WM : wmono bsegs ?mA ?m2, Hm : mem_inv bsegs ?m2 |- _ =>
         destruct (Lcw c s mf m2 (owned (Some g)) sp tp lo E 4 Henv1 Hclient MU WM Hm) as [Henv2 Hfr2];
         pose proof (Lcsep c s mf (owned (Some g)) sp tp lo E 4 Henv1 Hclient) as Hsep;
         assert (Hk2 : keeps bsegs (fp_of addr (owned (Some g))) mf m2)
           by (apply (disj_all_keeps bsegs _ _ mf m2 MU WM); unfold disj_all; refine (Forall_impl _ _ Hsep);
               intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I]);
         assert (HART2 : ART RT Σ m2)
           by (apply (ART_of_munch RT AF Σ mf m2 [(E, E + 4)] (bv_unsigned sp) HART0 ltac:(lia) MU WM);
               apply wclient_cons; [| apply wclient_nil];
               intros x Hx; exact (LAWC Σ c s mf (owned (Some g)) sp tp lo E 4 x HenvA1 Hclient Hx));
         eapply (er_tail g E Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m m2 lo);
         [ split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]
         | replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; exact HE0);
           exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono c s s m mf sp sp [] _ Hfr1 ltac:(lia) (fun x _ => I)) Hfr2)
         | first [ exact FR
                 | eapply (rw_cells_transport bsegs _ mf m2); [exact FR| exact MU| exact WM|];
                   cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]
         | exact HART2
         | exact Hm
         | first [ exact Hstk0
                 | eapply (stk_transport_disjoint bsegs); [exact Hstk0| exact MU| exact WM|];
                   cbn [disjoint_from]; split; [lia| exact I] ]
         | exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s mf m2 _ g Hf0
                    (proj1 (Hapi g eq_refl)) Hk2)
         | intros _; rewrite gzw_wz; assumption
         | exact Hfc
         | lia
         | unfold USTACK_TOP in Htop; lia ]
       end.
Qed.

Theorem gzerror_okA : gzerror_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                        client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzerror_stmtA, gz_contract_A, call_contract_A. intros f file E Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Hat & Ha1 & HE). subst a1.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
           (er_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file E (gzerror f) s) cf Hms HAp).
  - intros ms <-. exact (gzerror_w f file E ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                           s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat HE HBs Hlo Hfc HART Hcall Hapi).
  - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
    exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]]]].
Qed.

End Gzerror.
