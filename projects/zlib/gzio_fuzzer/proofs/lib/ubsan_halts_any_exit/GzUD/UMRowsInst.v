(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi MDriver MSafeFO MApiS MHarness MHarnessInst
  MLib MOpen MRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require MWRowsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UModels.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UMRowsInst () := KReplay.lz_vm "##j_K99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit3GzM5MApiS8api_rows01C!sx_4GzUD7UModels3UDS!stoI!stf:UMRowsInst8um_isinv!trm:um_dblocks!s{qi!s{iMW5MWApi8hd_dsinvI!yUbW9DInstance6dstate00!ts`6GzInst4GzSt4gptr!uie6MW!x]$mi!uj%!sxqlive!sxl7mi_dbud!swe9MWCompTop6oboundK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3!uVo5wcost!|}m;um_strerror!~xr_init2!s{m<!s{$deflate!tzsrese!vurd_param!#5rm8!s|$end!#6mq!wpwi_in!wpvi!wps8!s{$!vrf!#9d'gzputc_m!~z,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!tW$00I!srA0K!sr56VarMap1!t8$!#5d=0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!xy@CZ!sT$Checker_s!#;#0!tB$5Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fi!#=6A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and!#C5a!~D$7!#@K$G7gm_HDEF!sxm9gm_HQUIET!zZE5!sIE3!ve<3mul!sC=add!uJrRESET!szm8gm_DINIT!#7Yps_m!swk:gzfwrite!syb!#Qi$Read:gzread_rowC:!#;Bb!#O},4Rows:um_ob_law!#@;e!t'-<!#?C+_k!t$p>!#>I+_bl!t&}!#MWb!x/,;gzf!x0+!syi8gzgetc!yzoun!sxsgets!ujqseek!}ae!xa0;!{g%seek2!~bk=gzset!#Iy$!#3`f!#5T&:gm_HPARAMS!tyk9gzflush!#5Woprintf!yaooffset!sxf4MLib:gzrewind!tqodirect!sxobuffer!sxl<gzclearer!sziOpen8gzopen!w_k9gzclos!#<&l;!sw'r!#3=q:!#PJ&!#:|d!|G'!tz+w!#3:n7gm_DEND".
Local Open Scope Z_scope.

(** The U inflate state's invariant: none is needed (IInstance's inflateEnd frees the block unconditionally). *)
#[global] Instance um_isinv : ISInv UIS := { isinv _ := True }.

(** MRead's [I_RESET_BLK] / [I_RESET_INV]: the light inflateReset is the identity. *)
Lemma um_i_reset_blk : forall i, um_iblocks (um_i_reset i) = um_iblocks i.
Proof. reflexivity. Qed.

Lemma um_i_reset_inv : forall i : UIS, isinv i -> isinv (um_i_reset i).
Proof. intros i H. exact H. Qed.

(** The write cap's bounds (MWRowsG's, at the U state types). *)
Theorem um_ob_seek2 : forall (g : gzst gptr UDS UIS) k j,
  0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  MWCompTop.obound mi_dbud 23 105 (set_skip j (set_seek 1 g))
  <= MWCompTop.obound mi_dbud 23 105 g + MWCompTop.wcost 5 23 105 k.
Proof. exact (ob_seek2 O mi_dbud 12 ltac:(lia) 5 ltac:(lia) 23 105 ltac:(lia) ltac:(lia)). Qed.

Theorem um_ob0 : forall g : gzst gptr UDS UIS, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 ->
  MWCompTop.obound mi_dbud 23 105 g <= 138.
Proof.
  intros g Hs Ha Hse. unfold MWCompTop.obound, MWCompTop.rbud, skp. rewrite Hs, Ha, Hse. change (0 =? 0) with true.
  cbv iota.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Section InstK.
Context {CE__ : Ceiling}.

(** MRead's [I_INIT_K] at the light inflateInit2 (with the trivial [isinv]). *)
Theorem um_i_init2_k : forall X F FS, mspec (own_k X F FS) um_i_init2
  (fun r => match r with
            | inl i => fun s mo => own_k (iblk um_iblocks i ++ X) F FS s mo /\ isinv i
            | inr _ => own_k X F FS
            end).
Proof.
  intros X F FS. unfold um_i_init2, IInstance.gi_init2_of.
  eapply mspec_bind; [apply g_malloc_spec_k; unfold IInstance.GI_STATE_SIZE; lia|].
  intros [p|]; apply mspec_ret; intros s mo H; [split; [exact H| exact I]| exact H].
Qed.

(** MRead's [I_END_K] at the light inflateEnd. *)
Theorem um_i_end_k : forall X F FS i, isinv i ->
  mspec (own_k (iblk um_iblocks i ++ X) F FS) (um_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X F FS i _. unfold um_i_end, IInstance.gi_end_of.
  eapply mspec_seq; [apply (g_free_spec_k X i F FS)|]. intros _. apply mspec_ret. intros s mo Hk. exact Hk.
Qed.

End InstK.

Section Rows.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

Local Notation DSINV := (hd_dsinv mi_dsinv mi_dlive mi_dbud).
Local Notation OBOUND := (MWCompTop.obound mi_dbud 23 105).
Local Notation WCOST := (MWCompTop.wcost 5 23 105).

Theorem um_ob_laws : @ob_laws UDS UIS OBOUND WCOST.
Proof. exact (ob_laws_inst gfuel mi_dbud 12 ltac:(lia) 5 ltac:(lia) GFUEL 23 105 ltac:(lia) ltac:(lia)). Qed.

(** A premise of a write row (MWRowsG's [rows_g]) or a read row (MRowsInst's [inst_hyp]) at UModels' functions. *)
Local Ltac um_hyp :=
  first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact gm_DEND | exact gm_HPARAMS
        | exact GFUEL | exact um_ob_seek2 | exact um_i_init2_k | exact um_i_end_k | exact um_i_reset_blk
        | exact um_i_reset_inv | exact um_ob_laws | lia ].

Theorem um_api_rows : api_rows um_dblocks um_iblocks DSINV OBOUND WCOST um_strerror vsnprintf um_d_init2 um_d_deflate
  um_d_reset um_d_params um_d_end um_i_init2 um_i_inflate um_i_reset um_i_end gfuel.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_UMRowsInst ()) [] "##Zep%1p'2g0000p,4CE__g001BS10g002PS11g003^S12g0054S13g006IS14g007^g008oS15g00:CS16O1g00;QS17g00<cS18g00>5S19O4S1:g00?FQ15Q16O1Q11Q19g00@YS1;g00A7S1<Q!s%$g00A\S1=g00BAS1>O1O1S1?O1!s/%@Q1;!sO$=!s%$<!s+'!sN&A!sN%!s3%BO5S1Cg00Bf!s\$?O1S1DQ1@Q1BO3S1Eg00D8S1Fp,9vsnprintfg00ENS1G!v2&!uM$FcS1Hg00H:S1Ig00IOS1Jg00JeS1K!sO/L8S1L!s7/MMS1Mg00NdS1Ng00P9S1O!sG+p,5gfuelg00Q!s]'Q10!v=$2Q13Q14Q!tl1Q!tg-Q1HQ1IQ1JQ!tS-Q!tN-Q1MQ1NQ!t?6Q17Q18Q19!v6$=Q!vV%S1Pg00R]S1Qg00S=S1R!u;$SiS1SQ!s3&TIS1Tg00TgS1U!s8$UES1VQ!s3'cS1Wg00VGS1X!s;'W2S1Yg00WQS1ZQ1Zg00X1S1[g00XQS1\Q1Ug00Y<S1]Q1U!tb$>O1O2g00Y_S1^Q!s>&PO2S1_O4g00ZFS1`O7g00ZfQ!t8&Q1[O2S1ag00[Hf0f2g00\:g00\TS1bg00]4S1c!s}$]TQ!s8%nf0f2O2Q1cO3dg00^Z!t[%_9S1df1O3O4S1ei204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_WS1f!u@'!u0$f0i237__arith!sN$3S1gQ1DQ1Q!v{$Q!w'&Q1T!uE&!vt+`3!uZ,YQ!vb$Q1[Q1W!s=9\!vL$!vR%dO2S1hQ!vc,DO2S1iO4Q1`O7!siBi!s^$!sS'O7Q1aQ1e!u|%!up%!ug+`WQ1fQ1d!t/$!s1$D!s1$O2f0!ud'jg00a2S1kg00bDS1lp,5GFUEL!}J%!v#C!t{B!u[/@O2S1m!u[+!u+9!u#'@!tr/n!tT`g00cX!wD-;!#4K-o!z9$d;!s@$mQ1_O3O3!u'-BO2!u$Eg00d^Q1og00e;!vV$PO!{#$B!u</pg00eXS1qg00flS1r!~a+ORg00h?!#3t~!#3t=PQ!{Y&jQ1kQ!xo5nQ1pQ1qQ!u#3iP!u#~!u#wjc!u#;:Q1CQ1E!u0yg00l5S1sg00mRS1t!sG/!u-$g00nlS1ug010HS1vOJg011d!t{~!t{=Q1sQ!tq6Q1uQ!tg&37!tg~!tg_4G!tg~!tg_5Y!tg~!tg_6k!tg~!tg@g018;OGg019T!tR;!#3L~!#3LXg01:jOSg01<!#7S~!#7Su1=Q!u#~!u#w>!#5V~!#5V?OFg01@6!tM~!tM5Q1sOEg01A!#4r~!#4r^BY!wU~!wUECk!tM~!tMEE?!tMA!tJoOCg01FO!uf~!uf=g01G_!tH~!tH5g01I2!ur,Eg01JJ!tP;!#8`~!#8`[K^!u5,SOGOXo").
Qed.

(** projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's HRUN at UModels' functions, at this ceiling (MRowsInst.gm_hrun's proof at the U models). *)
Theorem um_hrun : pf80 vsnprintf ->
  forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops um_strerror vsnprintf um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2 um_i_inflate
              um_i_reset um_i_end) ghops gfuel cfg payload)
    (fun _ => lownA own_w X).
Proof.
  intros PF.
  exact (gz_hrun_inst um_strerror vsnprintf um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2
           um_i_inflate um_i_reset um_i_end gfuel um_dblocks um_iblocks DSINV OBOUND WCOST 138 (105 * KMAX + 114) CE__
           um_api_rows PF um_ob0 MWRowsG.gm_wc ltac:(unfold KMAX; lia) MWRowsG.gm_cap).
Qed.

End Rows.
