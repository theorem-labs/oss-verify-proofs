(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Definition err_pointer err := option_map bytes_le_to_Z
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn psegsAUS (fun _ => None) (SymEx2Expr.zw (AddrAUS.d_z_errmsg+8*(2-err))) 8).
Lemma pointer_cell err p :
 MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrAUS.d_z_errmsg+8*(2-err)) 8 p ->
 err_pointer err=Some (p mod 2^64).
Proof.
 intro H. unfold MemRel.cell in H. change Segs6a.s6a_segs with psegsAUS in H.
 unfold err_pointer. rewrite H. cbn [option_map]. f_equal.
 rewrite <- (Z_to_le_bytes_mod 8 p 64) by (change (8*Z.of_nat 8) with 64;lia).
 rewrite bytes_le_to_Z_to_le_bytes by (apply Z.mod_pos_bound;lia).
 change (8*Z.of_nat 8) with 64;apply Z.mod_mod;lia.
Qed.
Definition literal (n p:Z) := let t:=ZApiMisc.zmsg n in let bytes:=Z.of_nat (length t)+1 in
  (0<?p) && RoLitSAU.ro_lit_b p t && existsb (fun r=>(fst r=?p) && (snd r=?bytes)) GlobShzA.ASAN_GLOBALS_A &&
  (p <? AddrAUS.seg0_hi+4096) && (p+bytes+7 <=? AddrAUS.img_hi) &&
  (shadow_of AddrAUS.img_lo <=? AsanEmbed.shad (64*(p/64))) &&
  (AsanEmbed.shad (64*((p+bytes+63)/64)) <=? shadow_of AddrAUS.img_hi).
Definition err_ids := map (fun k=>Z.of_nat k-6) (seq 0 9).
Definition inflate_ids := map Z.of_nat (seq 10 18).
Lemma table_deflate : forallb (fun e=>match err_pointer e with Some p=>literal (ZIface.MSG_ERR e) p | None=>false end) err_ids =true.
Proof. vm_compute. reflexivity. Qed.
Lemma table_inflate : forallb (fun n=>forallb (literal n) (MsgA.msgA_addrs n)) inflate_ids =true.
Proof. vm_compute. reflexivity. Qed.
Definition message (n p:Z) :=
 (n=ZIface.MSG_NULL /\ p=0) \/ (n<>ZIface.MSG_NULL /\ literal n p=true).
Lemma deflate n p : ZdRepA.zmsg_defA n p -> message n (p mod 2^64).
Proof.
 intros [[-> ->]|(e & -> & E & C)].
 - left;split;reflexivity.
 - right;split.
   + unfold ZIface.MSG_ERR,ZIface.MSG_NULL. destruct ((e<? -6)||(2<?e))%bool;lia.
   + pose proof table_deflate as A. rewrite forallb_forall in A. specialize (A e).
     rewrite (pointer_cell _ _ C) in A. apply A. unfold err_ids.
     apply in_map_iff. exists (Z.to_nat (e+6)); split; [cbn;lia|apply in_seq;lia].
Qed.
Lemma inflate n p : ZiRepA.zmsg_infA n p -> message n p.
Proof.
 intros [[-> ->]|(E & I)];[left;auto|right;split;[unfold ZIface.MSG_NULL;lia|]].
 pose proof table_inflate as A. rewrite forallb_forall in A.
 assert (IN : In n inflate_ids) by (unfold inflate_ids;replace n with (Z.of_nat (Z.to_nat n)) by lia;apply in_map,in_seq;lia).
 specialize (A _ IN). rewrite forallb_forall in A. exact (A _ I).
Qed.
Lemma decode n p : literal n p=true -> let t:=ZApiMisc.zmsg n in
  0<p /\ RoLitSAU.ro_lit_b p t=true /\ In (p,Z.of_nat(length t)+1) GlobShzA.ASAN_GLOBALS_A /\
  ~ GlobShzA.relro_globA p /\ p+Z.of_nat(length t)+8<=AddrAUS.img_hi /\
  (shadow_of AddrAUS.img_lo <= AsanEmbed.shad (64*(p/64)) /\ AsanEmbed.shad (64*((p+(Z.of_nat(length t)+1)+63)/64)) <= shadow_of AddrAUS.img_hi).
Proof.
 unfold literal;cbn zeta. rewrite !andb_true_iff. intros ((((((POS & RO) & IN) & L) & H) & SL) & SH).
 apply Z.ltb_lt in POS,L. apply Z.leb_le in H,SL,SH. apply existsb_exists in IN as ([a k] & IN & C).
 apply andb_true_iff in C as [A K]. apply Z.eqb_eq in A,K;cbn in A,K;subst a k.
 split;[exact POS|]. split;[exact RO|]. split;[exact IN|]. split.
 - unfold GlobShzA.relro_globA. intros B. lia.
 - split;[lia|auto].
Qed.
