(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
Import ListNotations.
Open Scope Z_scope.

 
Definition ro_lit (a : Z) (s : list Z) : Prop :=
  (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true)
  /\ (forall m, Mem.mem_inv psegsS m -> Mem.bytes_at psegsS m a (map (Z_to_bv 8) (s ++ [0])))
  /\ Forall (fun c => 0 < c < 256) s.

 
Module GzMsg.
   
  Definition too_long : list Z := [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 97; 110; 32; 105; 110; 116].
   
  Definition eof : list Z := [117; 110; 101; 120; 112; 101; 99; 116; 101; 100; 32; 101; 110; 100; 32; 111; 102; 32; 102; 105; 108; 101].
   
  Definition size_t_ovf : list Z := [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 97; 32; 115; 105; 122; 101; 95; 116].
   
  Definition ungetc_room : list Z := [111; 117; 116; 32; 111; 102; 32; 114; 111; 111; 109; 32; 116; 111; 32; 112; 117; 115; 104; 32; 99; 104; 97; 114; 97; 99; 116; 101; 114; 115].
   
  Definition oom : list Z := [111; 117; 116; 32; 111; 102; 32; 109; 101; 109; 111; 114; 121].
   
  Definition state_corrupt : list Z := [115; 116; 97; 116; 101; 32; 99; 111; 114; 114; 117; 112; 116].
   
  Definition data_error : list Z := [99; 111; 109; 112; 114; 101; 115; 115; 101; 100; 32; 100; 97; 116; 97; 32; 101; 114; 114; 111; 114].
   
  Definition inflate_corrupt : list Z := [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 105; 110; 102; 108; 97; 116; 101; 32; 115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].
   
  Definition wr_len : list Z := [114; 101; 113; 117; 101; 115; 116; 101; 100; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 105; 110; 116].
   
  Definition puts_len : list Z := [115; 116; 114; 105; 110; 103; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 105; 110; 116].
   
  Definition printf_stall : list Z := [115; 116; 97; 108; 108; 101; 100; 32; 119; 114; 105; 116; 101; 32; 111; 110; 32; 103; 122; 112; 114; 105; 110; 116; 102].
   
  Definition deflate_corrupt : list Z := [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 100; 101; 102; 108; 97; 116; 101; 32; 115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].
End GzMsg.

 
Definition gz_ro_lits : list (Z * list Z) := [
  (AddrPS.a_gzread_1,     GzMsg.too_long);
  (AddrPS.a_gz_read_1,    GzMsg.eof);
  (AddrPS.a_gz_decomp_4,  GzMsg.eof);
  (AddrPS.a_gzgets_1,     GzMsg.eof);
  (AddrPS.a_gzungetc_2,   GzMsg.eof);
  (AddrPS.a_gzfread_1,    GzMsg.size_t_ovf);
  (AddrPS.a_gzfwrite_1,   GzMsg.size_t_ovf);
  (AddrPS.a_gzungetc_1,   GzMsg.ungetc_room);
  (AddrPS.a_gz_decomp_2,  GzMsg.oom);
  (AddrPS.a_gz_init_1,    GzMsg.oom);
  (AddrPS.a_gz_look_2,    GzMsg.oom);
  (AddrPS.a_gzerror_1,    GzMsg.oom);
  (AddrPS.a_gz_fetch_1,   GzMsg.state_corrupt);
  (AddrPS.a_gz_decomp_3,  GzMsg.data_error);
  (AddrPS.a_gz_decomp_1,  GzMsg.inflate_corrupt);
  (AddrPS.a_gzwrite_1,    GzMsg.wr_len);
  (AddrPS.a_gzputs_1,     GzMsg.puts_len);
  (AddrPS.a_gzvprintf_1,  GzMsg.printf_stall);
  (AddrPS.a_gz_comp_1,    GzMsg.deflate_corrupt)].

 
 
 
Definition ro_lit_b (a : Z) (s : list Z) : bool :=
  match image_bytes psegsS (a + Z.of_nat (length s) + 1) 7 with
  | Some sl => ro_bytes_b psegsS a (map (Z_to_bv 8) (s ++ [0]) ++ sl)
               && forallb (fun c => (0 <? c) && (c <? 256)) s && (0 <=? a) && (a + Z.of_nat (length s) + 8 <=? 2^64)
  | None => false
  end.

Lemma ro_bytes_b_app : forall l1 l2 A,
  ro_bytes_b psegsS A (l1 ++ l2) = ro_bytes_b psegsS A l1 && ro_bytes_b psegsS (A + Z.of_nat (length l1)) l2.
Proof.
  induction l1 as [|b l1 IH]; intros l2 A; cbn [app ro_bytes_b length].
  - replace (A + Z.of_nat 0) with A by lia. reflexivity.
  - destruct (seg_rom psegsS (Mem.wa A)); [| reflexivity].
    rewrite IH. replace (A + 1 + Z.of_nat (length l1)) with (A + Z.of_nat (S (length l1))) by lia.
    rewrite !andb_assoc. reflexivity.
Qed.

Lemma ro_bytes_b_ro : forall bs A i, ro_bytes_b psegsS A bs = true -> (i < length bs)%nat ->
  Mem.ro_addr psegsS (Mem.wa (A + Z.of_nat i)) = true.
Proof.
  induction bs as [|b bs IH]; intros A i H Hi; cbn [length] in Hi; [lia|]. cbn [ro_bytes_b] in H.
  destruct (seg_rom psegsS (Mem.wa A)) as [b'|]; [| discriminate H].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [_ H2].
  destruct i as [|i]; [replace (A + Z.of_nat 0) with A by lia; exact H2|].
  replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact H3| lia].
Qed.

Lemma forallb_pos_byte : forall l, forallb (fun c => (0 <? c) && (c <? 256)) l = true -> Forall (fun c => 0 < c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [constructor|]. cbn [forallb] in H. apply andb_prop in H as [Hc Hl].
  apply andb_prop in Hc as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. constructor; [lia| exact (IH Hl)].
Qed.

Lemma ro_lit_of_b : forall a s, ro_lit_b a s = true -> ro_lit a s.
Proof.
  intros a s H. unfold ro_lit_b in H.
  destruct (image_bytes psegsS (a + Z.of_nat (length s) + 1) 7) as [sl|] eqn:IB; [| discriminate H].
  pose proof (image_bytes_length psegsS 7 _ _ IB) as LS.
  apply andb_prop in H as [H HI]. apply andb_prop in H as [H LO]. apply andb_prop in H as [RB FB].
  apply Z.leb_le in HI. apply Z.leb_le in LO.
  assert (LF : length (map (Z_to_bv 8) (s ++ [0])) = S (length s)) by (rewrite length_map, length_app; cbn; lia).
  split; [| split].
  - intros x Hx. replace x with (a + Z.of_nat (Z.to_nat (x - a))) by lia.
    apply (ro_bytes_b_ro (map (Z_to_bv 8) (s ++ [0]) ++ sl) a); [exact RB|]. rewrite length_app, LF, LS. lia.
  - intros m MI. rewrite ro_bytes_b_app in RB. apply andb_prop in RB as [RB1 _].
    apply Mem.ro_bytes_at; [exact MI| exact LO| rewrite LF; lia| apply ro_bytes_b_sound; exact RB1].
  - exact (forallb_pos_byte _ FB).
Qed.

 
 
 
Lemma gz_ro_lits_ok : forall a s, In (a, s) gz_ro_lits -> ro_lit a s.
Proof.
  assert (H : forallb (fun p => ro_lit_b (fst p) (snd p)) gz_ro_lits = true) by (vm_compute; reflexivity).
  intros a s Hin. apply ro_lit_of_b. rewrite forallb_forall in H. exact (H (a, s) Hin).
Qed.

 
 
 
Fixpoint ro_range_b (lo : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => Mem.ro_addr psegsS (Z_to_bv 64 lo) && ro_range_b (lo + 1) n'
  end.

Lemma ro_range_b_ok : forall n lo x, ro_range_b lo n = true -> lo <= x < lo + Z.of_nat n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
Proof.
  induction n as [|n IH]; intros lo x H Hx; [lia|]. cbn [ro_range_b] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec x lo) as [->|NE]; [exact H1|]. apply (IH (lo + 1)); [exact H2| lia].
Qed.

 
Lemma errmsgstr_ro : forall x, AddrPS.d_errmsgstr <= x < AddrPS.d_errmsgstr + AddrPS.dz_errmsgstr + 7 ->
  Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
Proof.
  assert (H : ro_range_b AddrPS.d_errmsgstr (Z.to_nat (AddrPS.dz_errmsgstr + 7)) = true) by (vm_compute; reflexivity).
  intros x Hx. apply (ro_range_b_ok _ _ _ H). assert (D : 0 <= AddrPS.dz_errmsgstr) by (apply Z.leb_le; vm_compute; reflexivity).
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma strerror_m_bytes : forall e, Forall (fun c => 0 < c < 256) (StrError.strerror_m e).
Proof.
  assert (H : forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (StrError.bytes_of_string s)) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  intros e. unfold StrError.strerror_m. apply forallb_pos_byte. rewrite forallb_forall in H.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [LT|GE].
  - apply H. apply nth_In. exact LT.
  - rewrite nth_overflow by exact GE. reflexivity.
Qed.

 
Lemma ro_mrd_romP : forall m x, Mem.mem_inv psegsS m -> Mem.ro_addr psegsS x = true -> Mem.mrd psegsS m x = seg_rom psegsS x.
Proof.
  intros m x Hm Hro. unfold Mem.mrd. destruct (m x) as [b|] eqn:E; [| reflexivity].
  pose proof (Hm _ _ E) as Hf. rewrite Hro in Hf. discriminate Hf.
Qed.

 
Lemma strerror_ro_lit : forall e a m, Mem.mem_inv psegsS m ->
  AddrPS.d_errmsgstr <= a -> a + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrPS.d_errmsgstr + AddrPS.dz_errmsgstr ->
  Mem.bytes_at psegsS m a (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) -> ro_lit a (StrError.strerror_m e).
Proof.
  intros e a m MI LO HI (B0 & B1 & B).
  assert (RO : forall x, a <= x < a + Z.of_nat (length (StrError.strerror_m e)) + 8 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true)
    by (intros x Hx; apply errmsgstr_ro; lia).
  split; [exact RO| split; [| exact (strerror_m_bytes e)]].
  intros m' MI'. split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi).
  rewrite length_map, length_app in Hi. cbn [length] in Hi.
  assert (R : Mem.ro_addr psegsS (Mem.wa (a + Z.of_nat i)) = true) by (unfold Mem.wa; apply RO; lia).
  rewrite (ro_mrd_romP m' _ MI' R), (ro_mrd_romP m _ MI R). reflexivity.
Qed.

 
 
 
Lemma zmsg_ro_lit : forall msg a, ZRepP.zmsgP msg = Some a -> a <> 0 -> ro_lit a (ZApiMisc.zmsg msg).
Proof.
  intros msg a H N. unfold ZRepP.zmsgP in H.
  repeat match type of H with
         | (if (?x =? ?c) then _ else _) = _ =>
             let E := fresh "E" in destruct (Z.eqb_spec x c) as [E|E]; [subst x; injection H as <-|]
         | (if (10 <=? ?x) && (?x <=? 27) then _ else _) = _ =>
             let R := fresh "R" in let C := fresh "C" in
             destruct ((10 <=? x) && (x <=? 27)) eqn:R; [injection H as <-| discriminate H];
             apply andb_prop in R as [R R']; apply Z.leb_le in R; apply Z.leb_le in R';
             assert (C : x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15 \/ x = 16 \/ x = 17 \/ x = 18 \/ x = 19
                         \/ x = 20 \/ x = 21 \/ x = 22 \/ x = 23 \/ x = 24 \/ x = 25 \/ x = 26 \/ x = 27) by lia;
             clear R R'; repeat (destruct C as [->|C]); try subst x
         | None = Some _ => discriminate H
         end.
  1: exfalso; apply N; reflexivity.
  all: apply ro_lit_of_b; vm_compute; reflexivity.
Qed.
