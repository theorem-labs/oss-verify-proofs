(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzBytesS GzBytesL GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation RBc := (GzBytesL.RB GzBytesLC.WBc).

                                                                                     
Lemma gz_read_m_bytes : forall (f sf : nat) (len : Z) (g : gzst), RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => Forall (fun b => 0 <= b < 256) (fst r) /\ RBc (snd r))
    (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
       (ZHooksS.hooksS ZHooksD.G0) f sf f len g).
Proof. intros f sf len g H. exact (S_A40_bytes.read40 f f sf f len g H). Qed.

                                                                    
Lemma gz_read_runL_bytes : forall (n j : Z) (own : list N) (R : list Z * gzst -> list N -> Prop) (f sf : nat) (len : Z)
    (g : gzst), RBc g ->
  GzRunFacts.gz_runL n j ZHooksD.G0
    (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk f sf f len g) own R ->
  GzRunFacts.gz_runL n j ZHooksD.G0
    (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk f sf f len g) own (fun a kept => R a kept /\ Forall (fun b => 0 <= b < 256) (fst a)).
Proof.
  intros n j own R f sf len g HB H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & HR).
  pose proof (gz_read_m_bytes f sf len g HB gh a gh' (proj1 (proj2 SW)) E) as ((BY & _) & _).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [exact N|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|]. exact (conj HR BY).
Qed.

                                                                                                                     
                                            
Lemma rd_rbc_of : forall g, gz_bytes_ok g -> GzReadRun.gz_rdWB g -> GzReadM.gz_rhinv g -> RBc g.
Proof.
  intros g GB WB RH. split; [exact GB|]. split; [intros z st E; exact (proj1 WB z st E)|].
  pose proof (GzReadM.gz_rhinv_want g RH) as [[W1 W2] S2].
  destruct RH as (_ & _ & B & _).
  destruct B as [(S0 & I0 & _)|(Hp & bi & ii & bo & oo & Hi & Li & _)].
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite I0. exact Logic.I.
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite Hi. lia.
Qed.

                                                                              
Lemma rd_rbc_errmsg0 : forall g, RBc g -> RBc (gz_set_errmsg Z_OK GzNoMsg g).
Proof.
  intros g [GB SB]. split; [apply GzBytesS.gz_bytes_ok_set_errmsg; [exact GB| exact Logic.I]|].
  apply (GzBytesL.sb_eq _ g); [reflexivity| reflexivity| reflexivity| reflexivity| exact SB].
Qed.
