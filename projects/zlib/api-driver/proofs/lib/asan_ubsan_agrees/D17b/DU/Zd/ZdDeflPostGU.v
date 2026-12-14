(*              (Part D E15 M5, E7g,           ): ZdDeflPostU.srep_at_run for the header record's run
   (ZdDeflRepGU.deflate_evt_g: the model is deflate_core_g gzh on the run state set_strm (set_gzhead ds gh) ..).
   The model keeps, through the header states too:
   - the block ids (ZDefKeepG.deflate_core_g_gk's bk; a state deflateStateCheck refuses is returned as is);
   - the gzhead pointer (ZtKeepD.gzk_deflate_core_g);
   - the seven size fields: DU/ZtSizeKeepG.szg_deflate_core_g (model level; ZtKeepD's gzhead walk of the header
     states with the projection renamed to ZtSizeKeepD's szk,                  ).
   r2 (w-r2,                      ): the result's twin is BYTE-NORMAL, ZdNormW.normw X (window and pending_buf cells
   reduced to their low byte, which is all memory holds), so srep_at_run_g takes no dsk_bytes of X:
   srep_at_after_n files normw X with every srep_at component of X but the bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u DeflBlkApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD ZDefStatus ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdDeflRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflPostU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtSizeKeepD ZtSizeKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflPostGU () := KReplay.lz_vm "##iRI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Malloc<!s,%Blocks5block!t?>Z00I:!t?Z8ZlibSpec6zmodel6ZIface5zstrm!s~n<DeflateState=d!s3%_state00I!vM[2E18DSLayout7ds_ptrs00C;!suZ4D17b2DU2Zd6ZdRepU7srep_at!x?\3Lib5Frame5wmonoC:!tjb5DUImg5psegsC<!ssb3Tr22Sp5ZRepU5zsrep!{a25Logic2eq00C!xzx9ds_gzhead!v9a3D6U4DS6u<ds6u_scalars!szj;!sz$arrays!u}l9TreeM!s0$tree_lens!uzpwindowA!szj:!sz$prev!sxqhead!trren!sx^!wm34Prog3blk!{fy;ds_self_!t0|=ds!xy&_!u<~s!y1$!t0~ds!yA$!t0}Bds!yQ$ing_bu!wWq!#<E%7arr_len!#6I|!xW%!t-y7!xS&!t+}!#8U_!t+@>!xK1!#>am:dsk_ranges!#?_ndsizesU!syqk_inv!syg;ZdDeflPostU=!#AZ%_after!x,\!t#%7ZdNormW5normwC!#?s68eq_ind_r!y@y?set!yA0!uGjamap8!u%l>!u%'ettersF!#Ay$_!u2k!v@@:set!#3or!uF2A!uF-!t8&!ztf<!zt,GU=!#AU%_!z$%!t,s;pend!t''!vDzH!#>w&!xf|!t?2C!t?0!xq~ersJ!#@B+!uU~!uU0E!tA2!uW~ersH!#Ag&!x+~!x+1!t?0!uS~ersH!#C2&!uS~!uS1!t?0!uS~ersO!#DU1!uZ~!uZ0J!tF7!uar!#F$%3arr!#8'{!|u&!wo~!wo&D!{X$!wd~!wd/?!t;+!uK~ersD!#>$~!uK4!#<u2!t6zK!{A/!uR~!uR/F!tB3!uYb!#Cw0;normw_bytes".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Corollary szg_deflate_core_g_fields : forall gzh s flush,
  let X := fst (deflate_core_g gzh s flush) in
  ds_w_bits X = ds_w_bits s /\ ds_w_mask X = ds_w_mask s /\ ds_hash_bits X = ds_hash_bits s
  /\ ds_hash_mask X = ds_hash_mask s /\ ds_hash_shift X = ds_hash_shift s /\ ds_window_size X = ds_window_size s
  /\ ds_pending_buf_size X = ds_pending_buf_size s.
Proof.
  intros gzh s flush X. pose proof (szg_deflate_core_g gzh s flush) as E. fold X in E. unfold szk in E.
  injection E as E1 E2 E3 E4 E5 E6 E7. repeat split; assumption.
Qed.

(** the block ids through deflate_core_g: a state deflateStateCheck refuses comes back as is, else ZDefKeepG *)
Lemma bk_deflate_core_g : forall gzh s flush, DeflInvBk.bk (fst (deflate_core_g gzh s flush)) = DeflInvBk.bk s.
Proof.
  intros gzh s flush. destruct (deflateStateCheck s) eqn:D.
  - unfold deflate_core_g. rewrite D. reflexivity.
  - exact (proj1 (ZDefKeepG.deflate_core_g_gk gzh s flush D)).
Qed.

(* ===================================================================== *)
(** ** srep_at after the header record's run *)
(* ===================================================================== *)

Lemma windowA_normw : forall (m : mem) p X, DS6u.ds6u_windowA m p X -> DS6u.ds6u_windowA m p (normw X).
Proof.
  intros m p X H. unfold DS6u.ds6u_windowA in *. rewrite normw_window, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

Lemma pendA_normw : forall (m : mem) p X, DS6u.ds6u_pendA m p X -> DS6u.ds6u_pendA m p (normw X).
Proof.
  intros m p X H. unfold DS6u.ds6u_pendA in *. rewrite normw_pending_buf, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

(* one premise of srep_at_after at normw X (the former `all: first [...]` body, unchanged; names passed in) *)
Local Ltac postg_one X WA PBA :=
  first [ unfold normw; autorewrite with dsf; assumption
        | rewrite normw_window, amap8_len; assumption
        | rewrite normw_pending_buf, amap8_len; assumption
        | exact (windowA_normw _ _ _ WA)
        | exact (pendA_normw _ _ _ PBA)
        | exact (normw_bytes X)
        | destruct X; assumption ].

(** ZdDeflPostU.srep_at_after for the byte-normal twin normw X, without dsk_bytes of X *)
Lemma srep_at_after_n : forall (m m' : mem) L HA pv z ds S p gh z' X,
  ZdRepU.srep_at m L HA pv z ds S p gh -> wmono psegs m m' -> zsrep m' pv S z' -> ds_gzhead X = gh ->
  DS6u.ds6u_scalars m' S p X -> DS6u.ds6u_arrays m' S X -> TreeModel.tree_lens X ->
  DS6u.ds6u_windowA m' p X -> DS6u.ds6u_prevA m' p X -> DS6u.ds6u_headA m' p X -> DS6u.ds6u_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepU.dsk_ranges X -> ZdRepU.dsizesU X -> ZdRepU.dsk_inv X S p ->
  ZdRepU.srep_at m' L HA pv z' (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflPostGU ()) [] "##HTp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;S14Q10Q11Q!sA'pB1!s}$5Q15g002]Q14g003;!sA'g004NS16Q14Q16!s<'Q16g004lS17g006DS18!s9%7jQ16Q17Q18g0099f;f9f8f7f6f5f4f3f2O9g00:Lg00;Uf<f;O3g00<bf<f9f6f3O4g00>6S19!sw%>PS1:f3O1f5!sP$@0S1;f>!sz$4!sS$ADS1<f?f9!sH&BWS1=f6!ui$D4fAf:f7!s?$EHS1>fBf;f8!s6$FZS1?fCf<f9!s6$GlfDf=f:O3Q19g00I>S1@g00JPS1Af;O1Q1Af@O1!sF$!v-$@!t3$L2S1Bf<O1Q1BfA!sF5MVS1Cf=O1Q1CfB!sF5O8S1Df>O1Q1DfC!sF5PZS1Ef?O1Q1EfD!sF+6g00RCS1F!s1%S[S1G!tm$2Q!s:$Q1GfEO1O2!sV'Q!sQ'U;S1H!tx$!sQ+HfF!sQ8VYS1I!u'$!sQ+IfG!sQ8X7S1J!u6$!sQ+JfH!sQ%g00Y\S1KfD!uH$[2S1LfE!s2$\ES1MfFfJfI!sN$]XfRfQfPfOfNfMfLfKfJfIfHg00_6S1NfGO1fFfEfDg00`CS1O!t9$:g00`afGg00bGS1PQ1J!tv$1S1QO2S1RO1S1S!sQ$9Q16f0fJO3i201zpB0120S1TQ!sq'fGO1Q1TfCQ1Sg00cTfGQ1QO2O!t6&eCQ1RQ1PQ1G!t2'UO2S1V!uG$fd!sD$U!sV%!vA%:Q!u/%O1fIO3efBQ1;fQfKfJ!s?'4efAQ1<fQfK!s9'3ef@Q1=!sa+eg00hNfQfJfGf?O4f>Q1>fQ!sj,3ef=Q1?!s91g00im!s[&<O4!u[$@Q1AQ!v1%W!s4$9Q1@f0Q1AfMO1O3i211b!v6$1S1X!sY+!v6%Xf;Q1Wg00kJ!v6-AQ!uu&m;!uu2!t;%!u:&Q1AfL!tf$!s|$!{J%Q1B!t\&Y!s9,!{h+f0Q1B!tf'21o!tf$2S1Z!sh1!tk%Zf:Q1Yg00ng!tk-B!tk&10Z!tk2!tO-!tp+B!tp7C!tp&[!tp:C!tp%!tk'\!sc1!tk%\f9Q1[g012H!tk-C!tk'49!tk:C!tk-C!tk7D!tk&]!tk:D!tk1^!sc1!tk%^f8Q1]g015e!tk-D!tk'7V!tk:D!tk-D!tk7E!tk&_!tk:E!tk1`!sc1!tk%`f7Q1_g019B!tk-E!tk';:!tk:E!tk-E!tk,g01<mS1aQ1UQ1a!#4v-f0O2S1b!#6@+M!#4o$i231a!tq$3f6Q1G!tH'>A!~K5!sa&!tI+!#77-L!su%!v@%aQ1H!v;&c!tV-!tL+H!tL'!tG%S1d!s]+!v5%df5Q1cg01?k!v5-H!tk'AX!tk;H!tk6H!tk4I!tk&e!tk7I!tk3f!s]+!tk%ff4Q1eg01C@!tk-I!tk'Dm!tk;I!tk6I!tk4J!tk&g!tk7J!tk3h!s]'QQ1hf3Q1gg01FU!tg-J!tg'HI!tg;J!tg6J!tg+f2Q1!#7b'1ef1Q1L!#7b-1J8fG!{Y%M!s>&fKfJO3eOTi242IV!t{$4i252SZ!s2$5i262RG!s2$6i272LB!s2$7i282LH!s2$8i292LP!s2$9i2:2LW!s2$:i2;3EB!sW%;i2<3EH!s3%<i2=3EP!s3%=i2>3EW!s3%>i2?3ES!s3%?i2@3PBA!s3$@i2A3HD!s3%Ai2B2P!s2%Bi2C2W!s2%Ci2D2TL!s2$Di2E2AR!s2$Ei2F2SC!s2$Fi2G2GX!s2$Gi2H3ZS'!s3$Hi2I2WM!s2$Ii2J2S!s{%Ji2K1!sV%Ki2L2z!sU%Li2M2gh!s2$Mi2N1p!s1$Ni2O1S!s1$Oi2P2ds!s2$!v=%0i2Q2pv!s2$Qi2R2H!t1%Ri2S1!u,%Si2T2m!t1%Ti2U1m!s1$Uo").
Qed.

(** ZdDeflPostU.srep_at_run with deflate_core_g gzh as the model of the run *)
Lemma srep_at_run_g : forall (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv ma
    (gzh : gz_header),
  let X := fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  ZdRepU.srep_at m L HA pv z ds S p gh -> wmono psegs m m' ->
  DeflBlkApi6u.ZR6u m' S p (ZdDeflRepU.zp_of inp outp resv) X ->
  DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  zmsgU (cs_msg (ds_strm X)) = Some ma ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepU.dsk_ranges X -> dinv_m X ->
  ZdRepU.srep_at m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh inb cap flush inp outp resv ma gzh X SA WM ZR LZ EMA TIR TOR ADR DTR RG IM.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  pose proof (DeflInvBk.dkeep_of_bk _ _
                (bk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead set_strm] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
      as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (szg_deflate_core_g_fields gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepU.dsizesU X) by exact (dsizes_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepU.dsk_inv X S p).
  { pose proof SA as SA2. destruct SA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV0).
    apply (dsk_inv_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia. }
  apply (srep_at_after_n m m' L HA pv z ds S p gh _ X SA WM
           (zsrep_after m m' pv S z inp outp resv (ds_strm X) ma ZS WM ZL EMA TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB); try lia.
  all: assumption.
Qed.
