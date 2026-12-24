(* SCRATCH, runtime receipt pending. Buffer-return machine-state lift, 176-byte frame and thirteen saved words; s7 is PKT. Adapted from V210X VGbLift. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06 YO0f YK0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep YL08 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZCov ZFrame ZInv ZRow ZImpl1.
Import ListNotations.
Open Scope Z_scope.

Definition env_pro (regs fr : bvmap 5 word) (sv : nat -> word) (pv : nat -> Z) (dat : list byte) : env :=
  mkEnv (fun n => if Nat.leb 20 n && Nat.ltb n 52 then getr regs (Z_to_bv 5 (Z.of_nat (n - 20)))
                  else if Nat.leb 61 n && Nat.ltb n 74 then sv (n - 61)%nat
                  else if Nat.leb 100 n && Nat.ltb n 132 then reg_get fr (Z_to_bv 5 (Z.of_nat (n - 100)))
                  else Z_to_bv 64 (pv n))
        (fun k => match k with O => dat | _ => [] end).

Lemma pro_regs_ok : forall regs fr sv pv dat, getr regs 23%bv = Z_to_bv 64 (pv 15%nat) ->
 regs_ok (env_pro regs fr sv pv dat) pro_regs regs.
Proof.
intros regs fr sv pv dat H23 r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get pro_regs r) in change (getr rr r = sv_denot (env_pro regs fr sv pv dat) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity | rewrite denot_off0; unfold env_pro; cbn [ew]; exact H23] |]).
lia.
Qed.
Lemma pro_fregs_ok : forall regs fr sv pv dat, fregs_ok (env_pro regs fr sv pv dat) frs fr.
Proof.
intros regs fr sv pv dat r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get frs r) in change (reg_get rr r = sv_denot (env_pro regs fr sv pv dat) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.
Lemma pro_ew_pv : forall regs fr sv pv dat (n : nat), ((n < 20)%nat \/ (74 <= n < 100)%nat \/ (132 <= n)%nat) ->
  ew (env_pro regs fr sv pv dat) n = Z_to_bv 64 (pv n).
Proof.
intros regs fr sv pv dat n Hn. unfold env_pro. cbn [ew].
destruct (Nat.leb 20 n && Nat.ltb n 52) eqn:X1; [apply andb_prop in X1 as [X1 X1']; apply Nat.leb_le in X1; apply Nat.ltb_lt in X1'; lia|].
destruct (Nat.leb 61 n && Nat.ltb n 74) eqn:X2; [apply andb_prop in X2 as [X2 X2']; apply Nat.leb_le in X2; apply Nat.ltb_lt in X2'; lia|].
destruct (Nat.leb 100 n && Nat.ltb n 132) eqn:X3; [apply andb_prop in X3 as [X3 X3']; apply Nat.leb_le in X3; apply Nat.ltb_lt in X3'; lia|].
reflexivity.
Qed.
Lemma pro_u : forall regs fr sv pv dat (n : nat), ((n < 20)%nat \/ (74 <= n < 100)%nat \/ (132 <= n)%nat) -> 0 <= pv n < 2 ^ 64 ->
  u (env_pro regs fr sv pv dat) n = pv n.
Proof.
intros regs fr sv pv dat n Hn Hr. unfold u. rewrite pro_ew_pv by exact Hn.
rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia.
Qed.
Lemma pro_ew : forall regs fr sv pv dat (i : nat), (i < 32)%nat ->
  ew (env_pro regs fr sv pv dat) (rA i) = getr regs (Z_to_bv 5 (Z.of_nat i)).
Proof.
intros regs fr sv pv dat i Hi. unfold env_pro, rA. cbn [ew].
replace (Nat.leb 20 (20 + i) && Nat.ltb (20 + i) 52) with true by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia).
f_equal. f_equal. f_equal. lia.
Qed.

(* interval lists: pairwise apart (as CljrLift) *)
Fixpoint iv_all (a n : Z) (l : list (Z * Z)) : Prop :=
  match l with [] => True | (b, m) :: r => (a + n <= b \/ b + m <= a) /\ iv_all a n r end.
Fixpoint ivs_pw (l : list (Z * Z)) : Prop :=
  match l with [] => True | (a, n) :: r => iv_all a n r /\ ivs_pw r end.
Ltac dj := solve [match goal with H : _ \/ _ |- _ \/ _ =>
  let H' := fresh in destruct H as [H'|H'];
    [first [left; clear - H'; lia | right; clear - H'; lia] | first [right; clear - H'; lia | left; clear - H'; lia]] end].
(* the disjointness list stays folded (lia would split its disjunctions); unfolded locally per goal *)
Ltac djd D := let D' := fresh in pose proof D as D'; cbn [ivs_pw iv_all] in D';
  repeat match type of D' with _ /\ _ => let H := fresh "Dj" in destruct D' as [H D'] end;
  repeat match goal with H : (_ \/ _) /\ _ |- _ => destruct H end; dj.
Ltac to_u := repeat match goal with
  | |- context [bv_unsigned (ew ?E ?n)] => change (bv_unsigned (ew E n)) with (u E n)
  | H : context [bv_unsigned (ew ?E ?n)] |- _ => change (bv_unsigned (ew E n)) with (u E n) in H end.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Definition wd4 (m : word -> option byte) (a v : Z) : Prop :=
  forall k, (k < 4)%nat -> mbyte segs m (a + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v 4 k)).
Lemma chunk4g : forall E m base off k v, 0 <= v < 2 ^ 32 -> ew E k = Z_to_bv 64 v -> wd4 m (base + off) v ->
  chunk_ok segs E m base (mkChunk off (CVal 4 (SOff k 0))).
Proof.
intros E m base off k v Hv Hk Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 4 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite denot_off0, Hk, byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk8g : forall E m base off k v, 0 <= v < 2 ^ 64 -> ew E k = Z_to_bv 64 v -> word_mem segs m (base + off) v ->
  chunk_ok segs E m base (mkChunk off (CVal 8 (SOff k 0))).
Proof.
intros E m base off k v Hv Hk Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 8 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite denot_off0, Hk. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.

Theorem pro_lift : forall regs mem sv pv dat sp g c f p,
  frm_zero fp_csr -> getr regs 10%bv = Z_to_bv 64 0 ->
  getr regs 23%bv = Z_to_bv 64 (pv 15%nat) ->
  bv_unsigned (getr regs 24%bv) = pv 88%nat ->
  (forall o, 0 <= o < 72 -> writable_at segs mem (sp + o)) ->
  word_mem segs mem (p + 24) (pv 15%nat) ->
  1 <= pv 88%nat <= 2 ^ 31 ->
  bv_unsigned (getr regs 2%bv) = sp -> bv_unsigned (getr regs 19%bv) = g -> bv_unsigned (getr regs 8%bv) = c ->
  bv_unsigned (getr regs 20%bv) = f -> bv_unsigned (getr regs 18%bv) = p -> bv_unsigned (getr regs 9%bv) = pv 80%nat ->
  4096 <= sp -> sp + 176 <= 2 ^ 63 -> 4096 <= g -> g + 4 <= 2 ^ 47 -> 0 <= c -> c + 120 <= 2 ^ 47 ->
  0 <= f -> f + 76 <= 2 ^ 47 -> 0 <= p -> p + 36 <= 2 ^ 47 ->
  (forall j, (j < 13)%nat -> word_mem segs mem (sp + (72 + 8 * Z.of_nat j)) (bv_unsigned (sv j))) ->
  (forall i, 0 <= i < 4 -> writable_at segs mem (g + i)) ->
  wd4 mem (c + 112) (pv 80%nat) -> wd4 mem (c + 116) (pv 81%nat) ->
  word_mem segs mem f (pv 82%nat) -> word_mem segs mem (f + 8) (pv 83%nat) -> word_mem segs mem (f + 16) (pv 84%nat) ->
  wd4 mem (f + 64) (pv 85%nat) -> wd4 mem (f + 68) (pv 86%nat) -> wd4 mem (f + 72) (pv 87%nat) -> wd4 mem (p + 32) (pv 89%nat) ->
  2 <= pv 80%nat <= 2 ^ 21 -> 1 <= pv 81%nat <= 2 ^ 21 ->
  0 <= pv 82%nat < 2 ^ 64 -> 0 <= pv 83%nat < 2 ^ 64 -> 0 <= pv 84%nat < 2 ^ 64 ->
  0 <= pv 85%nat < 2 ^ 32 -> 0 <= pv 86%nat < 2 ^ 32 -> 0 <= pv 87%nat < 2 ^ 32 -> 0 <= pv 89%nat < 2 ^ 32 ->
  (forall n, In n [9; 10; 11; 12; 13; 14; 15; 16]%nat -> 4096 <= pv n <= 2 ^ 47) ->
  pv 9%nat <= pv 10%nat -> pv 11%nat <= pv 12%nat -> pv 13%nat <= pv 14%nat -> pv 15%nat <= pv 16%nat ->
  (forall a, (pv 9%nat <= a < pv 10%nat \/ pv 11%nat <= a < pv 12%nat \/ pv 13%nat <= a < pv 14%nat) -> writable_at segs mem a) ->
  Z.of_nat (length dat) = pv 16%nat - pv 15%nat ->
  (forall i, 0 <= i < pv 16%nat - pv 15%nat -> mbyte segs mem (pv 15%nat + i) = nth_error dat (Z.to_nat i)) ->
  ivs_pw [(sp, 176); (c + 112, 8); (f, 24); (f + 64, 12); (g, 4); (p + 24, 12);
          (pv 9%nat, pv 10%nat - pv 9%nat); (pv 11%nat, pv 12%nat - pv 11%nat); (pv 13%nat, pv 14%nat - pv 13%nat);
          (pv 15%nat, pv 16%nat - pv 15%nat)] ->
  st_okB segs (env_pro regs fp_regs sv pv dat) pro_inv (mkst regs (Z_to_bv 64 GB_RET) mem (seg_rom segs)).
Proof.
intros regs mem sv pv dat sp g c f p Hfrm H10 H23 H24 Hsw Hpd Rst Hsp Hg Hc Hf Hp H20 Rsp Rsp' Rg Rg' Rc0 Rc1 Rf0 Rf1 Rp0 Rp1 Hsv Hgw
  Hw4 Hh4 Hd0 Hd1 Hd2 Hl0 Hl1 Hl2 Hsz Rw Rh R82 R83 R84 Rl0 Rl1 Rl2 Rsz RP K0 K1 K2 K3 Hpw Hlen Hdat D.
set (E := env_pro regs fp_regs sv pv dat).
assert (EP : forall n, (n < 20)%nat \/ (74 <= n < 100)%nat \/ (132 <= n)%nat -> ew E n = Z_to_bv 64 (pv n)) by (intros n Hn; exact (pro_ew_pv regs fp_regs sv pv dat n Hn)).
assert (UP : forall n, (n < 20)%nat \/ (74 <= n < 100)%nat \/ (132 <= n)%nat -> 0 <= pv n < 2 ^ 64 -> u E n = pv n)
  by (intros n Hn Hr; exact (pro_u regs fp_regs sv pv dat n Hn Hr)).
assert (RP' : forall n, In n [9; 10; 11; 12; 13; 14; 15; 16]%nat -> 0 <= pv n < 2 ^ 64) by (intros n Hn; pose proof (RP n Hn); lia).
assert (V9 : u E 9 = pv 9%nat) by (apply UP; [lia|apply RP'; cbn; tauto]). assert (V10 : u E 10 = pv 10%nat) by (apply UP; [lia|apply RP'; cbn; tauto]).
assert (V11 : u E 11 = pv 11%nat) by (apply UP; [lia|apply RP'; cbn; tauto]). assert (V12 : u E 12 = pv 12%nat) by (apply UP; [lia|apply RP'; cbn; tauto]).
assert (V13 : u E 13 = pv 13%nat) by (apply UP; [lia|apply RP'; cbn; tauto]). assert (V14 : u E 14 = pv 14%nat) by (apply UP; [lia|apply RP'; cbn; tauto]).
assert (V15 : u E 15 = pv 15%nat) by (apply UP; [lia|apply RP'; cbn; tauto]). assert (V16 : u E 16 = pv 16%nat) by (apply UP; [lia|apply RP'; cbn; tauto]).
assert (V81 : u E 81 = pv 81%nat) by (apply UP; lia).
pose proof (RP 9%nat ltac:(cbn; tauto)). pose proof (RP 10%nat ltac:(cbn; tauto)). pose proof (RP 11%nat ltac:(cbn; tauto)).
pose proof (RP 12%nat ltac:(cbn; tauto)). pose proof (RP 13%nat ltac:(cbn; tauto)). pose proof (RP 14%nat ltac:(cbn; tauto)).
pose proof (RP 15%nat ltac:(cbn; tauto)). pose proof (RP 16%nat ltac:(cbn; tauto)).
assert (W : forall i, (i < 32)%nat -> ew E (rA i) = getr regs (Z_to_bv 5 (Z.of_nat i))) by (intros i Hi; exact (pro_ew regs fp_regs sv pv dat i Hi)).
assert (B2 : base_val E (Some (rA 2)) = sp) by (cbn [base_val]; rewrite W by lia; exact Hsp).
assert (B8 : base_val E (Some (rA 8)) = c) by (cbn [base_val]; rewrite W by lia; exact Hc).
assert (B18 : base_val E (Some (rA 18)) = p) by (cbn [base_val]; rewrite W by lia; exact Hp).
assert (B19 : base_val E (Some (rA 19)) = g) by (cbn [base_val]; rewrite W by lia; exact Hg).
assert (B20 : base_val E (Some (rA 20)) = f) by (cbn [base_val]; rewrite W by lia; exact Hf).
assert (U2 : u E (rA 2) = sp) by (unfold u; rewrite W by lia; exact Hsp). assert (U8 : u E (rA 8) = c) by (unfold u; rewrite W by lia; exact Hc).
assert (U18 : u E (rA 18) = p) by (unfold u; rewrite W by lia; exact Hp). assert (U19 : u E (rA 19) = g) by (unfold u; rewrite W by lia; exact Hg).
assert (U20 : u E (rA 20) = f) by (unfold u; rewrite W by lia; exact Hf). assert (U9 : u E (rA 9) = pv 80%nat) by (unfold u; rewrite W by lia; exact H20).
assert (W9 : ew E (rA 9) = Z_to_bv 64 (pv 80%nat)) by (rewrite <- H20, W by lia; symmetry; apply Z_to_bv_bv_unsigned).
assert (U24 : u E (rA 24) = pv 88%nat) by (unfold u; rewrite W by lia; exact H24).
Ltac ld := unfold lden; cbn [fst snd asum xr_lo xr_hi xd_lo xd_hi xd_s]; unfold uat; to_u; cbv [AY YEND AU UEND AV VEND PKT PEND].
assert (L9 : lden E ([AY], 0) = pv 9%nat) by (ld; rewrite V9; lia). assert (L10 : lden E ([YEND], 0) = pv 10%nat) by (ld; rewrite V10; lia).
assert (L11 : lden E ([AU], 0) = pv 11%nat) by (ld; rewrite V11; lia). assert (L12 : lden E ([UEND], 0) = pv 12%nat) by (ld; rewrite V12; lia).
assert (L13 : lden E ([AV], 0) = pv 13%nat) by (ld; rewrite V13; lia). assert (L14 : lden E ([VEND], 0) = pv 14%nat) by (ld; rewrite V14; lia).
assert (L15 : lden E ([PKT], 0) = pv 15%nat) by (ld; rewrite V15; lia). assert (L16 : lden E ([PEND], 0) = pv 16%nat) by (ld; rewrite V16; lia).
split; [split|].
- unfold st_okF. cbn [pro_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
  split; [exact (pro_fregs_ok regs fp_regs sv pv dat)|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hfrm|]. split; [reflexivity|]. split; [apply pro_regs_ok; exact H23|]. split.
  + split; [vm_compute; reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]]]].
      -- unfold region_ok. cbn [stk176 r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B2.
         split; [lia|]. split; [lia|]. split; [exact Hsw|].
         apply Forall_forall. intros ch Hin. apply in_map_iff in Hin as (j & <- & Hj). apply in_seq in Hj.
         assert (Ej : ew E (61 + j) = Z_to_bv 64 (bv_unsigned (sv j))).
         { rewrite Z_to_bv_bv_unsigned. unfold E, env_pro. cbn [ew].
           destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]; try lia; reflexivity. }
         apply (chunk8g E mem sp _ _ (bv_unsigned (sv j))); [apply bv_unsigned_in_range | exact Ej |].
         apply Hsv. lia.
      -- unfold region_ok. cbn [pavd r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B8.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
         ++ apply (chunk4g E _ c 112 (rA 9) (pv 80%nat)); [lia | exact W9 | exact Hw4].
         ++ apply (chunk4g E _ c 116 81 (pv 81%nat)); [lia | apply EP; lia | exact Hh4].
      -- unfold region_ok. cbn [l_pic r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B20.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
         ++ apply (chunk8g E _ f 0 82 (pv 82%nat)); [lia | apply EP; lia | rewrite Z.add_0_r; exact Hd0].
         ++ apply (chunk8g E _ f 8 83 (pv 83%nat)); [lia | apply EP; lia | exact Hd1].
         ++ apply (chunk8g E _ f 16 84 (pv 84%nat)); [lia | apply EP; lia | exact Hd2].
      -- unfold region_ok. cbn [l_ls r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B20.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
         ++ apply (chunk4g E _ f 64 85 (pv 85%nat)); [lia | apply EP; lia | exact Hl0].
         ++ apply (chunk4g E _ f 68 86 (pv 86%nat)); [lia | apply EP; lia | exact Hl1].
         ++ apply (chunk4g E _ f 72 87 (pv 87%nat)); [lia | apply EP; lia | exact Hl2].
      -- unfold region_ok. cbn [l_got r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B19.
         split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hgw; lia | apply Forall_nil].
      -- unfold region_ok. cbn [l_pks r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B18.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
         ++ apply (chunk8g E _ p 24 PKT (pv 15%nat)); [lia | apply EP; unfold PKT; lia | exact Hpd].
         ++ apply (chunk4g E _ p 32 aSZ (pv 89%nat)); [lia | apply EP; unfold aSZ; lia | exact Hsz].
    * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
      cbn [stk176 pavd l_pic l_ls l_got l_pks r_base r_lo r_hi]. rewrite B2, B8, B18, B19, B20.
      repeat split; djd D.
  + split; [|split].
    * cbn [atoms_ok f_atoms map app]. unfold afact_ok.
      cbv [PTR SPF BPF AY YEND AU UEND AV VEND PKT PEND aH].
      cbn [af_lo af_hi af_al2]. to_u.
      rewrite V9, V10, V11, V12, V13, V14, V15, V16, V81, U2, U8, U18, U19, U20, U9, U24.
      rewrite ?Z.pow_0_r, ?Z.mod_1_r. repeat split; lia.
    * split; [|exact I]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. rewrite denot_off0.
      change (ew E 30%nat) with (ew E (rA 10)). rewrite W by lia.
      assert (R10 : getr regs (Z_to_bv 5 (Z.of_nat 10)) = Z_to_bv 64 0) by (rewrite <- H10; f_equal; apply bv_eq; reflexivity). rewrite R10. vm_compute. reflexivity.
    * exact I.
- cbn [pro_inv bx_e sx_x xs_le xs_rs planes ext_ok]. split; [apply Forall_nil|].
  split.
  + apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]; unfold xreg_ok, in_x; cbn [xr_lo xr_hi xr_zs].
    * rewrite L9, L10. split; [lia|]. split; [lia|]. split; [intros a Ha; apply Hpw; left; exact Ha | apply Forall_nil].
    * rewrite L11, L12. split; [lia|]. split; [lia|]. split; [intros a Ha; apply Hpw; right; left; exact Ha | apply Forall_nil].
    * rewrite L13, L14. split; [lia|]. split; [lia|]. split; [intros a Ha; apply Hpw; right; right; exact Ha | apply Forall_nil].
  + split.
    * cbn [ss_mem sx_ss].
      repeat apply Forall_cons; try apply Forall_nil;
      unfold xr_disj; cbn [xr_lo xr_hi stk176 pavd l_pic l_ls l_got l_pks r_base r_lo r_hi];
        rewrite ?L9, ?L10, ?L11, ?L12, ?L13, ?L14, ?B2, ?B8, ?B18, ?B19, ?B20; djd D.
    * intros i j y z Hij Hi Hj. unfold xx_disj.
      destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; cbn in Hi, Hj;
        try (destruct i; discriminate); try (destruct j; discriminate); try discriminate; try lia;
        inversion Hi; inversion Hj; try subst y; try subst z; cbn [xr_lo xr_hi];
        rewrite ?L9, ?L10, ?L11, ?L12, ?L13, ?L14; djd D.
- split; [|split; apply Forall_nil]. apply Forall_cons; [|apply Forall_nil].
  unfold xdata_ok, in_d. cbn [pktx xd_lo xd_hi xd_s xd_d pro_inv bss bx_e sx_ss ss_mem bxx sx_x xs_rs planes].
  rewrite L15, L16.
  split; [lia|]. split; [lia|]. split; [lia|]. split.
  + intros a Ha. replace (ed E 0) with dat by reflexivity. exists (match nth_error dat (Z.to_nat (a - pv 15%nat)) with Some b => b | None => Z_to_bv 8 0 end).
    pose proof (Hdat (a - pv 15%nat) ltac:(lia)) as Hb. replace (pv 15%nat + (a - pv 15%nat)) with a in Hb by lia.
    assert (Hl : (Z.to_nat (a - pv 15%nat) < length dat)%nat) by lia.
    destruct (nth_error dat (Z.to_nat (a - pv 15%nat))) eqn:Hn; [split; [reflexivity | exact Hb]|].
    apply nth_error_None in Hn. lia.
  + split; repeat apply Forall_cons; try apply Forall_nil; unfold dr_disj, dx_disj;
      cbn [xr_lo xr_hi stk176 pavd l_pic l_ls l_got l_pks r_base r_lo r_hi xd_lo xd_hi];
      rewrite ?L9, ?L10, ?L11, ?L12, ?L13, ?L14, ?L15, ?L16, ?B2, ?B8, ?B18, ?B19, ?B20; djd D.
Qed.

End s.
