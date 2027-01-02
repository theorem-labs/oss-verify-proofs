(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipModeTableAU GzipModeReadAU GzipModeStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Step := GzipModeStepAU.
Module Read := GzipModeReadAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Lemma keep_byte W (m m' : mem) x b :
  0<=x<2^64 -> munch W m m' -> outside W x ->
  ov_read_bytes psegsAUS m (wa x) 1=Some [b] -> ov_read_bytes psegsAUS m' (wa x) 1=Some [b].
Proof.
  intros valid keep away byte. rewrite ov_rdn,rdn_unfold in *. unfold mrd in *. rewrite keep; [exact byte|].
  rewrite wa_unsigned by lia. exact away.
Qed.

Lemma kept_input R m base p bs :
  0<p -> gz_blkA m p -> bytes_at psegsAUS m base (map (Z_to_bv 8) bs) -> Forall (fun b=>0<=b<256) bs ->
  GzOpenSAU.str_shA R m base (Z.of_nat (length bs)) (Z.of_nat (length bs)) ->
  base+Z.of_nat (length bs)<=p \/ p+248<=base ->
  forall m' i c, munch [(p,p+248)] m m' -> nth_error bs i=Some c -> Read.readable R m' (base+Z.of_nat i) c.
Proof.
  intros positive (_ & _ & state) bytes chars sh apart m' i c keep at_c.
  destruct (Read.byte_at _ _ _ _ _ _ bytes chars sh at_c) as (valid & value & data & shade & read & k & check & ok).
  pose proof sh as (_ & string & _). assert (index : (i<length bs)%nat) by (apply nth_error_Some;congruence).
  refine (conj valid (conj value (conj data (conj shade (conj _ (ex_intro _ k (conj _ ok))))))).
  - eapply keep_byte; [lia|exact keep|cbn [outside];lia|exact read].
  - eapply keep_byte; [|exact keep| |exact check].
    + unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
    + cbn [outside]. split; [eapply shadow_apart;[exact string|exact state|lia]|exact I].
Qed.

Section Loop.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables sp p : Z.
Variables gp tp fd path : word.
Variables (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation ev m off ptr g a1 scratch char :=
  (evtF psegsAUS R Q (MS (Step.regs sp gp tp p ptr fd path g a1 scratch char) F
    (wz (AddrAUS.f_gz_open+off)) fc None m (seg_rom psegsAUS))).

Lemma advance m ptr g a1 scratch char c :
  0<=ptr<2^47 -> Read.readable R m (ptr+1) c ->
  (forall a1', ev m (if c=?0 then 0x364 else 0x1cc) (ptr+1) g a1' scratch (wz c)) ->
  ev m 0x1e8 ptr g a1 scratch char.
Proof.
  intros valid readable next. unfold Step.regs in *. replace (ptr+1+1) with (ptr+2) in next by ring. zstep. brF_f wrap. replace (wz ptr) with (wz (ptr+1-1)) by (f_equal;ring). eapply Read.following; [exact readable|].
  intros a1'. do 2 zstep. destruct (Z.eqb_spec c 0) as [->|nz].
  - if_false. zstep. apply next.
  - pose proof readable as (_ & byte & _). brF_t taken. apply next.
Qed.

Lemma constant_keep m m' :
  p+248<=sp -> Step.constant_slot m sp -> munch [(p,p+248)] m m' -> wmono psegsAUS m m' -> Step.constant_slot m' sp.
Proof.
  intros apart slot writes mono. unfold Step.constant_slot in *. eapply rw_cells_transport; [exact slot|exact writes|exact mono|cbn [disjoint_from cells_size csize];lia].
Qed.

Lemma loop (rest : list Z) :
  forall (m : mem) ptr c g a1 scratch j0 j28 j48 j68 j104 j124 j136,
  0<=ptr<2^47 -> 0<c<256 -> Forall (fun b=>0<b<256) rest ->
  0<p -> p+248<=sp -> sp+176<=2^47 -> gz_blkA m p -> gz_fpA R p -> rng R sp 176 ->
  rng R GzipModeTableAU.jt_base 312 -> mem_inv psegsAUS m -> Step.constant_slot m sp ->
  rw_cells psegsAUS m p (Step.state_fields g j0 j28 j48 j68 j104 j124 j136) ->
  (forall m' i ch, munch [(p,p+248)] m m' -> nth_error (rest++[0]) i=Some ch ->
        Read.readable R m' (ptr+1+Z.of_nat i) ch) ->
  (forall m' last g' a1' scratch',
    gz_scan (c::rest) g=Some g' -> rw_cells psegsAUS m' p (Step.state_fields g' j0 j28 j48 j68 j104 j124 j136) ->
    munch [(p,p+248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    ev m' 0x364 last g' a1' scratch' (wz 0)) ->
  (forall m' last g' a1' scratch' char',
    gz_scan (c::rest) g=None -> rw_cells psegsAUS m' p (Step.state_fields g' j0 j28 j48 j68 j104 j124 j136) ->
    munch [(p,p+248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    ev m' 0x5ac last g' a1' scratch' char') ->
  ev m 0x1cc ptr g a1 scratch (wz c).
Proof.
  induction rest as [|n rest IH]; intros m ptr c g a1 scratch j0 j28 j48 j68 j104 j124 j136
    valid byte chars positive apart top blk range stack table inv slot fields reads done refused;
    eapply Step.handle; first [eassumption|idtac].
  - intros g' m' u v w result cells writes mono inv'.
    specialize (reads m' O 0 writes eq_refl). rewrite Z.add_0_r in reads.
    eapply advance; [exact valid|exact reads|]. intro u'.
    eapply done; [rewrite U.gz_scan_cons,result; reflexivity|exact cells|exact writes|exact mono|exact inv'].
  - intros u v w result. eapply refused; [rewrite U.gz_scan_cons,result;reflexivity|exact fields|apply munch_refl|apply wmono_refl|exact inv].
  - intros g' m' u v w result cells writes mono inv'.
    inversion chars as [|? ? value rest_chars]; subst.
    pose proof (reads m' O n writes eq_refl) as readable. rewrite Z.add_0_r in readable.
    eapply advance; [exact valid|exact readable|]. intro u'. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)).
    eapply IH; first [exact (constant_keep _ _ apart slot writes mono)|eassumption|exact (proj1 readable)|idtac].
    + eapply gz_blkA_munch; [lia| |exact blk|exact writes]. intros x band. cbn [outside].
      destruct blk as (_ & _ & legal). unfold amem_rng in legal. lia.
    + intros m2 i ch stores item. replace (ptr+1+1+Z.of_nat i) with (ptr+1+Z.of_nat (S i)) by lia.
      eapply reads; [eapply munch_trans; eassumption|exact item].
    + intros m2 last g2 u2 v2 scan cells2 stores writable inv2.
      eapply done; [rewrite U.gz_scan_cons,result;exact scan|exact cells2|eapply munch_trans;eassumption|eapply wmono_trans;eassumption|exact inv2].
    + intros m2 last g2 u2 v2 w2 scan cells2 stores writable inv2.
      eapply refused; [rewrite U.gz_scan_cons,result;exact scan|exact cells2|eapply munch_trans;eassumption|eapply wmono_trans;eassumption|exact inv2].
  - intros u v w result. eapply refused; [rewrite U.gz_scan_cons,result;reflexivity|exact fields|apply munch_refl|apply wmono_refl|exact inv].
Qed.
End Loop.
