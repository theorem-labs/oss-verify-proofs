(** * GzU.UGzOpenLoop — gz_open's mode loop on gzio's UBSan 1.4 image ([usegs]), from GzP.GzOpenLoop (1.4)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)

    zlib 1.4 (       , 2026-11-08; TL 11:20Z s1 / 11:40Z s2: restated by         before the D4 cut;         11:18Z:
    the 1.3.1 U tops' registers and pcs are not 1.4's).  gz_open's [while ( *mode)] loop at 0x17590..0x175b4
    ('+'..'x' through the jump table at 0x10800): each byte updates the state block's mode / direct / level /
    strategy fields and the registers holding the mode, the direct word, 'x' and the 'e' / 'N' open flags, as
    [GzLib.parse_mode] does ([GzOpenLoop.pm_step], 1.4: 'G' and 'N' too); '+' leaves for the free at 0x17750.
    The UBSan build keeps the byte in s5 and the mode pointer in s2 at the byte (the plain build: t5, and s1 past
    it), the direct word / mode / 'x' in a1 / a2 / a5, the 'e' / 'N' flags OR-ed into s3, and checks the mode
    pointer for a wrap ([beq s2, a4] with a4 = -1, trap 0x178d0) before it reads the next byte.

           2026-11-12 (minigzip's UBSan image MU at zlib 1.4): the pcs were moved by the relocation, the jump
    table's address in t6 was not: MU sets t6 = 0x1083c at 0x17ba0 / 0x17bb8 (auipc + addi; the same address as on
    the plain image), so [go_ms_u] carries 67644 (was gzio's 67584 = 0x10800). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzOpenLoop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The machine during the loop (UBSan 1.4): a0 the state, a1 / a2 / a5 the direct word, the mode and 'x', s3 the
    'e' / 'N' flags ([pm_flags]); a3 = 1, a4 = -1 (the wrap check), a6 = GZ_WRITE, a7 = O_NONBLOCK, t0 = 9,
    t1 = 77, t2 = 4, t3 = 3, t4 = O_CLOEXEC, t5 = 2, t6 the jump table, s4 = GZ_READ; s2 the mode pointer at the
    byte, s5 the byte (at the head), s6 scratch. *)
Definition go_ms_u (pc : Z) (p : gzmode) (ra sp gp tp s0 s1 s2 s5 s6 s7 s8 s9 s10 s11 : word) (A : Z)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp (wz 9) (wz 77) (wz 4) s0 s1 (wz A) (wz (pm_direct p)) (wz (pm_mode p)) (wz 1) (wz (-1))
          (wz (b2z (pm_excl p))) (wz 31153) (wz 2048) s2 (wz (pm_flags p)) (wz 7247) s5 s6 s7 s8 s9 s10 s11
          (wz 3) (wz 524288) (wz 2) (wz 67636))  (* mgz-w r11: t6 = the release jump table 0x10834 (auipc + addi at 0x17afc / 0x17b14; the move gave 0x10831 by an end-of-block rule) *)
     F (wz pc) fc None m (seg_rom usegs).

Definition go_char_post_u (c : Z) (p : gzmode) (ra sp gp tp s0 s1 s2 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match pm_step c p with
  | Some p' => exists s5 s6 m', ms' = go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0xd8)%Z) p' ra sp gp tp s0 s1 s2 s5 s6 s7 s8 s9 s10 s11 A F fc m'
                 /\ rw_cells usegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
  | None => exists s5 s6, ms' = go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z) p ra sp gp tp s0 s1 s2 s5 s6 s7 s8 s9 s10 s11 A F fc m
  end.

Ltac go_run_u :=
  repeat (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_gz_open + 0xd8)%Z) in let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z) in lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail
         | _ => zstep
         end).

(** One byte at the loop head 0x17590. *)
Lemma go_char_u : forall c p ra sp gp tp s0 s1 s2 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m,
  0 < c < 256 -> 0 <= A -> A + 248 < 2 ^ 64 ->
  rw_cells usegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv usegs m ->
  evt usegs (go_char_post_u c p ra sp gp tp s0 s1 s2 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0xc4)%Z) p ra sp gp tp s0 s1 s2 (wz c) s6 s7 s8 s9 s10 s11 A F fc m).
Proof.
  intros c p ra sp gp tp s0 s1 s2 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m Hc HA0 HA1 Hcells Hmi.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold go_cells in Hcells.
  (* the 'e' / 'N' flags are bits of s3; with them concrete, every arm's s3 is a literal *)
  destruct (pm_cloexec p) eqn:Ec1, (pm_nonblock p) eqn:Ec2;
  unfold go_ms_u, pm_flags; rewrite ?Ec1, ?Ec2;
  (zstep; zstep; brf K;
   [ zstep; zstep; brf K2;
     [ (* below '+' or above 'x': ignored *)
       apply evt_done; unfold go_char_post_u; cbv beta; rewrite (pm_step_other c p ltac:(lia));
       do 3 eexists; split; [ unfold go_ms_u, pm_flags; rewrite ?Ec1, ?Ec2; reflexivity |];
       split; [eassumption|]; split; [eassumption|]; split; eassumption
     | (* '+'..'x' through the jump table: one case per byte *)
       assert (Ec : c = 43 + Z.of_nat (Z.to_nat (c - 43))) by lia;
       assert (Hk : (Z.to_nat (c - 43) < 78)%nat) by lia;
       remember (Z.to_nat (c - 43)) as k eqn:Ek; clear Ek;
       do 78 (destruct k as [|k];
              [ vm_compute in Ec; subst c;
                first [ exfalso; lia
                      | go_run_u; apply evt_done; unfold go_char_post_u; cbv beta;
                        lazymatch goal with
                        | |- context [pm_step ?c0 ?p0] =>
                            let v := eval cbn -[pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy
                                               pm_set_direct pm_set_nonblock] in (pm_step c0 p0) in
                            change (pm_step c0 p0) with v
                        end;
                        cbv iota;
                        unfold go_ms_u, pm_flags;
                        cbn [pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy pm_set_direct
                             pm_set_nonblock pm_cloexec pm_nonblock pm_mode pm_direct pm_excl];
                        rewrite ?Ec1, ?Ec2;
                        first [ do 2 eexists; reflexivity
                              | do 3 eexists; split; [reflexivity|];
                                split; [eassumption|]; split; [eassumption|]; split; eassumption ] ]
              | ]);
       exfalso; lia ]
   | (* a digit: the level *)
     assert (Hd : 48 <= c <= 57) by lia;
     zstep; zstep; zstep;
     apply evt_done; unfold go_char_post_u; cbv beta; rewrite (pm_step_digit c p Hd);
     do 3 eexists; split;
     [ unfold go_ms_u, pm_flags; cbn [pm_set_level pm_cloexec pm_nonblock]; rewrite ?Ec1, ?Ec2; reflexivity |];
     lazymatch goal with H : rw_cells _ _ A _ |- _ => rewrite (land255 c ltac:(lia)) in H end;
     split; [eassumption|]; split; [eassumption|]; split; eassumption ]).
Qed.

(** Where the loop leaves: 0x17644 with the parsed mode, or the free at 0x17750 after a '+'. *)
Definition go_loop_post_u (o : option gzmode) (ra sp gp tp s0 s1 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match o with
  | Some p' => exists s2 s5 s6 m',
                 ms' = go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0x178)%Z) p' ra sp gp tp s0 s1 s2 s5 s6 s7 s8 s9 s10 s11 A F fc m'
                 /\ rw_cells usegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
  | None => exists p'' s2 s5 s6 m',
                 ms' = go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0x284)%Z) p'' ra sp gp tp s0 s1 s2 s5 s6 s7 s8 s9 s10 s11 A F fc m'
                 /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
  end.

(** The rest of the mode string survives the loop's stores: it lies outside the head, or in rodata. *)
Lemma str_transport_u : forall (m m1 : mem) A S1 l, munch [(A, A + 136)] m m1 -> mem_inv usegs m1 ->
  bytes_at usegs m S1 l -> ((S1 + Z.of_nat (length l) <= A \/ A + 136 <= S1) \/ ro_bytes usegs S1 l) ->
  bytes_at usegs m1 S1 l.
Proof.
  intros m m1 A S1 l MU Hmi Hb [Hd|Hro].
  - apply (bytes_at_agree usegs m m1 S1 _ Hb). apply (munch_agree1 m m1 A); [exact MU| exact Hd].
  - destruct Hb as (H0 & Hl & _). apply ro_bytes_at; assumption.
Qed.

(** The loop from its head 0x17590 with the byte [c] (at [S1]) in s5, s2 = [S1], and the rest of the mode string
    at [S1 + 1]. *)
Lemma go_loop_u : forall rest c p ra sp gp tp s0 s1 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m S1,
  0 < c < 256 -> Forall (fun x => 0 < x < 256) rest -> 0 <= A -> A + 248 < 2 ^ 64 -> 0 <= S1 ->
  bytes_at usegs m (S1 + 1) (gz_bytes (rest ++ [0])) ->
  (S1 + 1 + zlen rest + 1 <= A \/ A + 136 <= S1 + 1) \/ ro_bytes usegs (S1 + 1) (gz_bytes (rest ++ [0])) ->
  rw_cells usegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv usegs m ->
  evt usegs (go_loop_post_u (parse_mode (c :: rest) p) ra sp gp tp s0 s1 s7 s8 s9 s10 s11 A
               j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms_u (symaddr (Symbols.Ubsan.s_gz_open + 0xc4)%Z) p ra sp gp tp s0 s1 (wz S1) (wz c) s6 s7 s8 s9 s10 s11 A F fc m).
Proof.
  induction rest as [|c' rest IH];
    intros c p ra sp gp tp s0 s1 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m S1
           Hc Hr HA0 HA1 HS0 Hb Hd Hcells Hmi;
    (eapply evt_cut; [apply go_char_u; eassumption|]);
    intros ms1 Hp; unfold go_char_post_u in Hp; rewrite parse_mode_cons;
    destruct (pm_step c p) as [p'|] eqn:Ep.
  - (* the last byte, then the NUL *)
    destruct Hp as (s5' & s6' & m1 & -> & Hc1 & MU1 & WM1 & MI1). cbn [parse_mode].
    pose proof (str_transport_u m m1 A (S1 + 1) _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at usegs m1 (S1 + 1) (gz_bytes ([] ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map. cbn [length app] in *. unfold zlen in Hd. cbn [length] in Hd. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof Hb1' as (_ & HbL & _). cbn [length Z.of_nat] in HbL.
    pose proof (u8ro_read usegs m1 (S1 + 1) _ 0 _ (wz (S1 + 1)) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms_u. zstep. brf K; [exfalso; lia|]. zstep. zstep. zstep. if_lit. zstep.
    apply evt_done. unfold go_loop_post_u. do 4 eexists. split; [reflexivity|].
    split; [exact Hc1|]. split; [exact MU1|]. split; [exact WM1| exact MI1].
  - destruct Hp as (s5' & s6' & ->). apply evt_done. unfold go_loop_post_u.
    exists p, (wz S1), s5', s6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
  - (* the next byte *)
    destruct Hp as (s5' & s6' & m1 & -> & Hc1 & MU1 & WM1 & MI1).
    apply Forall_cons_iff in Hr. destruct Hr as [Hc' Hr].
    pose proof (str_transport_u m m1 A (S1 + 1) _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at usegs m1 (S1 + 1) (gz_bytes ((c' :: rest) ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map, length_app. unfold zlen in Hd. cbn [length] in *. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof Hb1' as (_ & HbL & _). cbn [length] in HbL. rewrite length_map, length_app in HbL. cbn [length] in HbL.
    pose proof (u8ro_read usegs m1 (S1 + 1) _ 0 _ (wz (S1 + 1)) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms_u. zstep. brf K; [exfalso; lia|]. zstep. zstep. zstep.
    rewrite (u8_lit c' ltac:(lia)). brf K3; [| exfalso; lia].
    apply (proj1 (bytes_at_app usegs m1 (S1 + 1) [Z_to_bv 8 c'] _)) in Hb1'. destruct Hb1' as [_ Hb2].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb2.
    assert (Hd2 : (S1 + 1 + 1 + zlen rest + 1 <= A \/ A + 136 <= S1 + 1 + 1)
                  \/ ro_bytes usegs (S1 + 1 + 1) (gz_bytes (rest ++ [0]))).
    { destruct Hd as [Hd|Hd]; [left; unfold zlen in *; cbn [length] in Hd; lia| right].
      cbn [gz_bytes app map ro_bytes] in Hd. exact (proj2 Hd). }
    eapply evt_mono.
    { apply (IH c' p' ra sp gp tp s0 s1 s6' s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m1 (S1 + 1));
        [lia| exact Hr| exact HA0| exact HA1| lia| exact Hb2| exact Hd2| exact Hc1| exact MI1]. }
    intros ms2 Hp2. unfold go_loop_post_u in *. destruct (parse_mode (c' :: rest) p') as [p''|].
    + destruct Hp2 as (s2' & s5'' & s6'' & m2 & -> & Hc2 & MU2 & WM2 & MI2).
      exists s2', s5'', s6'', m2. split; [reflexivity|]. split; [exact Hc2|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
    + destruct Hp2 as (p3 & s2' & s5'' & s6'' & m2 & -> & MU2 & WM2 & MI2).
      exists p3, s2', s5'', s6'', m2. split; [reflexivity|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
  - destruct Hp as (s5' & s6' & ->). apply evt_done. unfold go_loop_post_u.
    exists p, (wz S1), s5', s6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
Qed.
