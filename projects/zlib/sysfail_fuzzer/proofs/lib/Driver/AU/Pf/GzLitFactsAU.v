(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU.
Import ListNotations.
Open Scope Z_scope.

 
Definition lit_fact_b (q : Z * list Z) : bool :=
  let a := fst q in
  let n := Z.of_nat (length (snd q)) in
  match image_bytes psegsAUS (a + n + 1) 7 with
  | Some sl => ro_bytes_b psegsAUS (a + n + 1) sl && (0 <? a) && (n <=? 40) && (AddrAUS.img_lo <=? a)
               && (a + n + 8 <=? AddrAUS.img_hi) && (a + n + 8 <=? SHB)
  | None => false
  end.

Lemma lit_facts_all : forallb lit_fact_b RoLitSAU.gz_ro_lits = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gz_lit_factsA : forall (a : Z) (s : list Z) (m : word -> option byte),
  In (a, s) RoLitSAU.gz_ro_lits -> Mem.mem_inv psegsAUS m ->
  Mem.bytes_at psegsAUS m a (map (Z_to_bv 8) (s ++ [0]))
  /\ Forall (fun c => 0 < c < 256) s
  /\ 0 < a /\ Z.of_nat (length s) <= 40
  /\ (exists slack : list byte,
        length slack = 7%nat /\ Mem.bytes_at psegsAUS m (a + Z.of_nat (length s) + 1) slack)
  /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsAUS (Z_to_bv 64 x) = true)
  /\ AddrAUS.img_lo <= a /\ a + Z.of_nat (length s) + 8 <= AddrAUS.img_hi
  /\ amem_rng a (Z.of_nat (length s) + 8).
Proof.
  intros a s m Hin MI.
  destruct (RoLitSAU.gz_ro_lits_ok a s Hin) as (RO & BY & FA).
  pose proof lit_facts_all as HA. rewrite forallb_forall in HA. specialize (HA (a, s) Hin).
  unfold lit_fact_b in HA. cbn [fst snd] in HA.
  destruct (image_bytes psegsAUS (a + Z.of_nat (length s) + 1) 7) as [sl|] eqn:IB; [| discriminate HA].
  pose proof (image_bytes_length psegsAUS 7 _ _ IB) as LS.
  apply andb_prop in HA as [HA H6]. apply andb_prop in HA as [HA H5]. apply andb_prop in HA as [HA H4].
  apply andb_prop in HA as [HA H3]. apply andb_prop in HA as [RB H2].
  apply Z.ltb_lt in H2. apply Z.leb_le in H3. apply Z.leb_le in H4. apply Z.leb_le in H5. apply Z.leb_le in H6.
  assert (SHB64 : SHB <= 2 ^ 64) by (apply Z.leb_le; vm_compute; reflexivity).
  split; [exact (BY m MI) |]. split; [exact FA |]. split; [exact H2 |]. split; [exact H3 |].
  split.
  - exists sl. split; [exact LS |].
    apply Mem.ro_bytes_at; [exact MI | lia | rewrite LS; lia | apply ro_bytes_b_sound; exact RB].
  - split; [exact RO |]. split; [exact H4 |]. split; [exact H5 |].
    left. lia.
Qed.
