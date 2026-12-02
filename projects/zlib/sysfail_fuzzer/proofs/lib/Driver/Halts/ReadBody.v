(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Nodes NodesEvs Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ReadFrame ReadOpen ReadLoop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Body.
Context {rc : runConstT}.
Variable rs : Z.
Variable F : Fs.Fs.
Variable P : Fs.ino -> Prop.

Lemma map_file_read : forall data (off : word) (want : Z), 0 <= want < 2^64 ->
  map bv_unsigned (file_read data off (Z_to_bv 64 want))
  = firstn (Z.to_nat want) (skipn (Z.to_nat (bv_unsigned off)) (map bv_unsigned data)).
Proof.
  intros data off want Hw. rewrite file_read_unguarded. unfold word_to_nat. rewrite unsigned_lit by lia.
  rewrite skipn_map, firstn_map. reflexivity.
Qed.

Lemma off_add_len : forall (off : word) (bs : list byte),
  0 <= bv_unsigned off + Z.of_nat (length bs) < 2^64 ->
  bv_unsigned (off + len_word bs)%bv = bv_unsigned off + Z.of_nat (length bs).
Proof.
  intros off bs H. rewrite bv_add_unsigned. unfold len_word. rewrite unsigned_lit.
  - apply bv_wrap_small. unfold bv_modulus. cbn. lia.
  - pose proof (bv_unsigned_in_range _ off). unfold bv_modulus in *. cbn in *. lia.
Qed.

Lemma body_step : forall fd path (st : rd_st (ptr:=bptr)) s mo tr x s' mo',
  RINV F P fd st mo ->
  tsafe nstep nsafe (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path st s) mo ->
  tpath nstep (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path st s) mo tr (Ok (x, s')) mo' ->
  match x with inl st' => RINV F P fd st' mo' | inr r => loop_out F P r end.
Proof.
  intros fd path st s mo tr x s' mo' (HF & Hcap & Hlen & Hent) HS Hp.
  unfold read_loop_body in HS, Hp. cbv zeta in HS, Hp.
  unfold mbind at 1 in HS. apply tsafe_ebind in HS as [HSg HSk].
  unfold mbind at 1 in Hp. apply tpath_ebind in Hp as [[_ E]|(tr1 & [g s1] & mo1 & tr2 & Hp1 & Hp2 & _)]; [discriminate E|].
  pose proof (grow_phase st s mo tr1 g s1 mo1 Hcap Hlen HSg Hp1) as HG.
  specialize (HSk _ _ _ Hp1). cbn [fst snd] in HSk, Hp2.
  destruct g as [st1|].
  2:{ apply (tpath_mret (st:=nstep)) in Hp2 as (E & _ & _). injection E as -> _. exact I. }
  destruct HG as (Ec & Hcap1 & Hlt1 & Efd1 & Efs1).
  set (len := zlength (rd_content st)) in *.
  set (want := if 65536 <? rd_cap st1 - len then 65536 else rd_cap st1 - len) in *.
  assert (Hw : 1 <= want <= rd_cap st1 - len).
  { subst want. rewrite Ec in Hlt1. fold len in Hlt1. destruct (Z.ltb_spec 65536 (rd_cap st1 - len)); lia. }
  assert (Hlen0 : 0 <= len) by (unfold len, zlength; lia).
  assert (Hw64 : 0 <= want < 2^64) by (unfold MAX_INPUT in Hcap1; lia).
  apply tpath_sys_then' in Hp2 as (rsp & mo2 & evs & Hst & HC).
  destruct (nstep_dec_read fd rs want mo1 rsp mo2 evs Hw64 Hst) as (_ & a' & Hd' & Ha').
  destruct HC as [(E & _ & _ & _)|(a & tr3 & Hd & Hp3 & _)]; [discriminate E|].
  rewrite Hd' in Hd. injection Hd as <-.
  destruct a' as [e|bs].
  - rewrite (tpath_seq_ret _ _ _ _ _ _ _ _ Hp3). exact I.
  - destruct Ha' as (p & off & Hlk & _ & Ebs & Emo2).
    assert (HF1 : m_fs mo1 = F) by (rewrite (m_fs_of_fsys _ _ Efs1); exact HF).
    rewrite Efd1 in Hlk. destruct (Hent p off Hlk) as (HP & Hoff & Hc).
    rewrite HF1 in Ebs.
    assert (Hmap : map bv_unsigned bs = firstn (Z.to_nat want) (skipn (length (rd_content st)) (fbytes F p))).
    { rewrite Ebs. unfold fbytes. rewrite map_file_read by exact Hw64. rewrite Hoff, Nat2Z.id. reflexivity. }
    pose proof (length_file_read_le_count (Fs.fs_ino_data F p) off want Hw64) as Hbl.
    rewrite <- Ebs in Hbl.
    destruct (Nat.eqb_spec (length bs) 0) as [Hz|Hnz].
    + apply (tpath_mret (st:=nstep)) in Hp3 as (E & _ & _). injection E as -> _. cbn [loop_out].
      exists p. split; [exact HP|]. rewrite Ec.
      apply (content_eof (fbytes F p) (rd_content st) (Z.to_nat want)); [exact Hc| lia|].
      rewrite <- Hmap. destruct bs; [reflexivity| cbn in Hz; lia].
    + apply (tpath_mret (st:=nstep)) in Hp3 as (E & -> & _). injection E as -> _.
      unfold RINV. cbn [rd_content rd_cap]. rewrite Ec.
      assert (Hlen2 : zlength (rd_content st ++ u8s_of_bytes bs) <= rd_cap st1).
      { unfold zlength, u8s_of_bytes in *. rewrite length_app, length_map. subst len. unfold zlength in Hw. lia. }
      split; [rewrite Emo2; exact HF1|].
      split; [exact Hcap1|]. split; [exact Hlen2|].
      intros p' off' Hlk'. rewrite Emo2, m_fds_with_fds, fd_lookup_insert, bv_eqb_refl in Hlk'.
      injection Hlk' as <- <-. split; [exact HP|].
      assert (Hle : bv_unsigned off + Z.of_nat (length bs) <= 2 * MAX_INPUT).
      { rewrite Hoff. unfold zlength in Hw, Hlen2. subst len. unfold u8s_of_bytes in Hlen2.
        rewrite length_app, length_map in Hlen2. lia. }
      split.
      * rewrite off_add_len by (pose proof (bv_unsigned_in_range _ off); unfold MAX_INPUT in *; unfold bv_modulus in *; cbn in *; lia).
        rewrite Hoff. unfold u8s_of_bytes. rewrite length_app, length_map. lia.
      * unfold u8s_of_bytes. rewrite Hmap. exact (content_step (fbytes F p) (rd_content st) (Z.to_nat want) Hc).
Qed.

Lemma loop_content : forall fuel fd path (st : rd_st (ptr:=bptr)) s mo tr r s' mo',
  RINV F P fd st mo ->
  tsafe nstep nsafe (mloop fuel (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path) st s) mo ->
  tpath nstep (mloop fuel (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path) st s) mo tr (Ok (r, s')) mo' ->
  loop_out F P r.
Proof.
  induction fuel as [|fuel IH]; intros fd path st s mo tr r s' mo' HI HS Hp; cbn [mloop] in HS, Hp.
  - apply (tpath_munr (st:=nstep)) in Hp as (E & _ & _). discriminate E.
  - unfold mbind in HS. apply tsafe_ebind in HS as [HS1 HS2].
    apply tpath_mbind_any in Hp as [[_ E]|(tr1 & x & s1 & mo1 & tr2 & Hp1 & Hp2 & _)]; [discriminate E|].
    pose proof (body_step fd path st s mo tr1 x s1 mo1 HI HS1 Hp1) as Hx.
    specialize (HS2 _ _ _ Hp1). cbn [fst snd] in HS2.
    destruct x as [st'|r0].
    + exact (IH fd path st' s1 mo1 tr2 r s' mo' Hx HS2 Hp2).
    + apply (tpath_mret (st:=nstep)) in Hp2 as (E & _ & _). injection E as -> _. exact Hx.
Qed.
End Body.
