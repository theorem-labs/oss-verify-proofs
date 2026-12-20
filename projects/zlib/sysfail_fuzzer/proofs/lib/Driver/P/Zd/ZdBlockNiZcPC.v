(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p Defl6xApipE DeflEarly6pE DeflRank6pE DeflFront6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdSafe0bPE ZdDeflInstPE ZdRepP ZdParamsNiHzP ZdLib2DP ZdLib3DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdC1P ZdRdiProjP ZdRdiBsP ZdPblSmallP ZdBlockNiZcP ZdSafeIncPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiDeflU.
Open Scope Z_scope.

 
Lemma pg_pgeE : forall (fx : Model.PropExec.FPState) ROM S,
  @Defl6xApipE.deflate_run6pg fx ROM S -> @DeflEarly6pE.deflate_run6pge fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma pge_orE : forall (fx : Model.PropExec.FPState) ROM S1 S2,
  @DeflEarly6pE.deflate_run6pge fx ROM S1 -> @DeflEarly6pE.deflate_run6pge fx ROM S2 ->
  @DeflEarly6pE.deflate_run6pge fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

 
Lemma pge_monoE : forall (fx : Model.PropExec.FPState) ROM (S1 S2 : gz_header -> deflate_state -> Z -> Prop),
  (forall gzh ds f, S1 gzh ds f -> S2 gzh ds f) ->
  @DeflEarly6pE.deflate_run6pge fx ROM S2 -> @DeflEarly6pE.deflate_run6pge fx ROM S1.
Proof.
  intros fx ROM S1 S2 INC H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD (INC _ _ _ HS) R10 R11 R2 R1).
Qed.

 
Lemma safe_incE : forall gzh ds f, ZdLib3DP.SAFEP3 gzh ds f ->
  ((ZdSafe0bPE.SAFEG6pB gzh ds f \/ DeflEarly6pE.SAFEE gzh ds f) \/ DeflRank6pE.SAFER gzh ds f) \/
  DeflFront6pE.SAFEF gzh ds f.
Proof.
  intros gzh ds f H. unfold ZdLib3DP.SAFEP3, ZdLib2DP.SAFEP in H.
  destruct H as [[[G|E]|R]|F].
  - left; left; left. exact (ZdSafeIncPE.zsi_safeg_inc _ _ _ G).
  - left; left; right. exact (ZdSafeIncPE.zsi_safee_inc _ _ _ E).
  - left; right. exact (ZdSafeIncPE.zsi_safer_inc _ _ _ R).
  - right. exact (ZdSafeIncPE.zsi_safef_inc _ _ _ F).
Qed.

 
Definition DRG6pBE : forall fx : Model.PropExec.FPState, @Defl6xApipE.deflate_run6pg fx CalleeKits6p.ROM6p ZdSafe0bPE.SAFEG6pB :=
  fun fx => @ZdDeflInstPE.deflate_run6pg_PB fx ZdDeflGzU.deflate_core_g_null.

Definition DRGPE (fx : Model.PropExec.FPState) :=
  pge_orE fx CalleeKits6p.ROM6p _ _ (pg_pgeE fx _ _ (DRG6pBE fx)) (@DeflEarly6pE.deflate_run6pge_P6 fx).

Definition DRGP3E : forall fx : Model.PropExec.FPState, @DeflEarly6pE.deflate_run6pge fx CalleeKits6p.ROM6p ZdLib3DP.SAFEP3 :=
  fun fx => pge_monoE fx CalleeKits6p.ROM6p ZdLib3DP.SAFEP3 _ safe_incE
              (pge_orE fx CalleeKits6p.ROM6p _ _
                 (pge_orE fx CalleeKits6p.ROM6p _ _ (DRGPE fx) (@DeflRank6pE.deflate_run6pge_rank_P6 fx))
                 (@DeflFront6pE.deflate_run6pge_front_P6 fx)).

 
Theorem dpt_ni_zc_closed : forall {rc : runConstT} (ni : Z),
  @ZdParamsNiHzP.deflateParams_stmtP_ni rc (ZdRepP.srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) ZdBlockNiZcP.TREP0 ni.
Proof.
  intros rc ni.
  exact (@ZdBlockNiZcP.dpt_ni_zc rc ZdLib3DP.SAFEP3 DRGP3E
           (@ZdC1P.dfacts0_zcP ZdRdiProjP.mi0_zcP ZdRdiBsP.bslibv0_zcP ZdPblSmallP.pbl_small0_ZcP)
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.rdi_params_switch14 ni).
Qed.
