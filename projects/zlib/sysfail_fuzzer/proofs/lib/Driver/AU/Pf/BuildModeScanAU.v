(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Scan.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw:Z.
  Definition regs (value tmp index:word) := mkR x1 x2 x3 x4 tmp x6 x7 (wz rw) (wz mode) value (wz (shadow_of rw)) index (wz 113) (wz 97) (wz (Z.land rw 7+3)) (wz 114) (wz 119) x18 (wz SHB) (wz (18446744073709551615-mode)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
  #[local] Abbreviation ev m off r := (evtF psegsAUS R Q (MS r F (wz (addr! (AddrAUS.f_build_mode+off))) fc None m (seg_rom psegsAUS))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma decide m c tmp index :
    0<=c<256 -> image_range ->
    (c=0 -> ev m 0x278 (regs (wz 0) tmp index)) ->
    (c=114 -> ev m 0x234 (regs (wz 1) tmp index)) ->
    (c=119 \/ c=97 -> ev m 0x234 (regs (wz 2) tmp index)) ->
    (c<>0 -> c<>114 -> c<>119 -> c<>97 -> ev m 0x240 (regs (wz c) tmp index)) ->
    ev m 0x214 (regs (wz c) tmp index).
  Proof.
    intros byte image stop read write other. unfold regs in *.
    zstep. rewrite build_mode_siteSU_proof.lts_small by lia.
    destruct (Z_le_dec c 113) as [small|large].
    - brF_t yes. zstep. destruct (Z.eq_dec c 97) as [->|diff].
      + brF_f no. do 2 zstep. apply write;auto.
      + brF_t yes2. zstep. destruct (Z.eq_dec c 0) as [->|nz].
        * brF_t B0. apply stop;reflexivity.
        * brF_f live. zstep. apply other;lia.
    - brF_f no. zstep. destruct (Z.eq_dec c 114) as [->|diff].
      + brF_t yes. zstep. apply read;reflexivity.
      + brF_f next. zstep. destruct (Z.eq_dec c 119) as [->|diff2].
        * brF_t yes. do 2 zstep. apply write;auto.
        * brF_f next2. zstep. apply other;lia.
  Qed.

  Lemma load m ptr c tmp index :
    0<=ptr<2^47 -> 0<=c<256 -> rng R ptr 1 -> rng R (shadow_of ptr) 1 ->
    ov_read_bytes psegsAUS m (wz (shadow_of ptr)) 1=Some [Z_to_bv 8 0] ->
    ov_read_bytes psegsAUS m (wz ptr) 1=Some [Z_to_bv 8 c] -> image_range ->
    ev m 0x214 (regs (wz c) (wz 0) index) -> ev m 0x200 (regs (wz ptr) tmp index).
  Proof.
    intros pos byte dr sr check ch image K. unfold regs,shadow_of in *. do 4 zstep. if_false.
    zstep. cbv beta. rewrite unsigned_lit8 by lia. exact K.
  Qed.
  Definition position (i:Z) := wz (i+1).

  Lemma advance m i value tmp :
    0<=mode<2^47 -> 0<=i<=7 -> image_range ->
    (forall tmp',ev m 0x200 (regs (wz (mode+(i+1))) tmp' (position (i+1)))) ->
    ev m 0x240 (regs value tmp (position i)).
  Proof.
    intros pos offset image K. unfold regs,position in *. do 2 zstep. rewrite Z.mod_small by lia. do 3 zstep. brF_t safe. replace (i+1+1) with (i+2) in K by lia. apply K.
  Qed.

  Lemma store m v old k tmp index :
    0<=rw<2^47 -> rw mod 4=0 -> (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) ->
    mem_inv psegsAUS m -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    ov_read_bytes psegsAUS m (wz (shadow_of rw)) 1=Some [Z_to_bv 8 k] ->
    rw_cells psegsAUS m rw [C4 old] -> image_range ->
    (forall m',rw_cells psegsAUS m' rw [C4 (wz v)] -> munch [(rw,rw+4)] m m' ->
      wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      ev m' 0x240 (regs (wz v) (wz k) index)) ->
    ev m 0x234 (regs (wz v) tmp index).
  Proof.
    intros pos align [-> | (code & allowed)] inv data shade shadow cell image K.
    all: unfold regs,shadow_of in *;
      pose proof (munch_refl [(rw,rw+4)] m) as mu;pose proof (wmono_refl psegsAUS m) as wm.
    - do 2 zstep. if_false. zstep. eapply K;eassumption.
    - zstep. rewrite ASegKitA.sxb_small by lia. zstep. brF_t taken. zstep.
      rewrite ASegKitA.lts_land7p3_20 by lia. zstep. eapply K;eassumption.
  Qed.
  Definition update (old ch:Z) :=
    if ch=?114 then DslZlibS.GZ_R else if (ch=?119) || (ch=?97) then DslZlibS.GZ_W else old.
  Local Notation W := [(rw,rw+4)].

  Lemma walk (body:list Z) i old m tmp :
    0<=mode /\ mode+8<=2^47 -> 0<=i /\ i+Z.of_nat (length body)<=7 ->
    Forall (fun ch=>0<ch<256) body -> image_range ->
    0<=rw<2^47 -> rw mod 4=0 -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m rw [C4 (wz old)] ->
    (forall m',munch W m m' -> exists k,(k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) /\
      ov_read_bytes psegsAUS m' (wz (shadow_of rw)) 1=Some [Z_to_bv 8 k]) ->
    (forall m' j ch,munch W m m' -> nth_error (body++[0]) j=Some ch ->
      let a:=mode+(i+Z.of_nat j) in rng R a 1 /\ rng R (shadow_of a) 1 /\
      ov_read_bytes psegsAUS m' (wz (shadow_of a)) 1=Some [Z_to_bv 8 0] /\
      ov_read_bytes psegsAUS m' (wz a) 1=Some [Z_to_bv 8 ch]) ->
    (forall m' final_index,rw_cells psegsAUS m' rw [C4 (wz (fold_left update body old))] ->
      munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      ev m' 0x278 (regs (wz 0) (wz 0) final_index)) ->
    ev m 0x200 (regs (wz (mode+i)) tmp (position i)).
  Proof.
    revert i old m tmp. induction body as [|ch rest IH];intros i old m tmp mode_ok count chars image rw_ok align data shade inv cell protected reads K.
    - destruct (reads m O 0 (munch_refl W m) eq_refl) as (dr & sr & check & byte). rewrite Z.add_0_r in dr,sr,check,byte.
      eapply load with (c:=0);[cbn in count;lia|lia|exact dr|exact sr|exact check|exact byte|exact image|].
      eapply decide;[lia|exact image| |lia|intuition lia|lia].
      intros _. apply K;[exact cell|apply munch_refl|apply wmono_refl|exact inv].
    - inversion chars as [|? ? ch_ok rest_ok];subst.
      destruct (reads m O ch (munch_refl W m) eq_refl) as (dr & sr & check & byte). rewrite Z.add_0_r in dr,sr,check,byte.
      cbn [length] in count. rewrite Nat2Z.inj_succ in count.
      assert (resume:forall mm val scratch,rw_cells psegsAUS mm rw [C4 (wz (update old ch))] ->
        munch W m mm -> wmono psegsAUS m mm -> mem_inv psegsAUS mm ->
        ev mm 0x240 (regs val scratch (position i))).
      { intros mm val scratch next written mono valid. eapply advance;[lia|lia|exact image|]. intro t.
        eapply (IH (i+1) (update old ch) mm t);try eassumption;try lia.
        - intros mx w. apply protected. eapply munch_trans;eassumption.
        - intros mx j c w member. specialize (reads mx (S j) c ltac:(eapply munch_trans;eassumption) member).
          rewrite Nat2Z.inj_succ in reads. replace (i+Z.succ (Z.of_nat j)) with (i+1+Z.of_nat j) in reads by lia. exact reads.
        - intros mx index result more wm vi. apply K;[exact result|eapply munch_trans;eassumption|eapply wmono_trans;eassumption|exact vi]. }
      eapply load with (c:=ch);[lia|lia|exact dr|exact sr|exact check|exact byte|exact image|].
      eapply decide;[lia|exact image|lia| | |].
      + intros ->. destruct (protected m (munch_refl W m)) as (k & allowed & checked).
        eapply (store m 1 (wz old) k);try eassumption. intros mv new wr wm im. eapply resume;[exact new|exact wr|exact wm|exact im].
      + intros [-> | ->];destruct (protected m (munch_refl W m)) as (k & allowed & checked);
          eapply (store m 2 (wz old) k);try eassumption.
        all: intros mv new wr wm im;eapply resume;[exact new|exact wr|exact wm|exact im].
      + intros nz no_r no_w no_a. eapply resume;[|apply munch_refl|apply wmono_refl|exact inv].
        unfold update.
        rewrite (proj2 (Z.eqb_neq _ _) no_r), (proj2 (Z.eqb_neq _ _) no_w), (proj2 (Z.eqb_neq _ _) no_a). exact cell.
  Qed.
End Scan.
