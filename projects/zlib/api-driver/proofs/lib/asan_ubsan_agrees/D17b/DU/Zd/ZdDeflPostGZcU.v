(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                     , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D E15 M5, E7g,           ): ZdDeflPostZcU.srep_at_run for the header record's run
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdDeflRepZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflPostZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtSizeKeepD ZtSizeKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflPostGZcU () := KReplay.lz_vm "##jgI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Malloc<!s,%Blocks5block!t?>Z00I:!t?Z8ZlibSpec6zmodel6ZIface5zstrm!s~n<DeflateState=d!s3%_state00I!vM[2E18DSLayout7ds_ptrs00C;!suZ4D17b2DU2Zd6ZdRepU:srep_at_hz!z:>Z!ymI1!si@1!yK\3Lib5Frame5wmonoC:!uvb5DUImg5psegsC<!ssb3Tr22Sp5ZRepU8z!vo$hz!|p25Logic2eq00C!z1x9ds_gzhead!v<a3D6U4DS6u<ds6u_scalars!szj;!sz$arrays!u}l9TreeM!s0$tree_lens!uzpwindowA!szj:!sz$prev!sxqhead!trren!sx^!wm34Prog3blk!{fy;ds_self_!t0|=ds!xy&_!u<~s!y1$!t0~ds!yA$!t0}Bds!yQ$ing_bu!wWq!#=T%7arr_len!#6I|!xW%!t-y7!xS&!t+}!#8U_!t+@>!xK1!#?pndsk_ranges!s|n7dsizesU!syqk_inv!syg=ZdDeflPostZcU=!#Bk&after!x/\!t%%7ZdNormW5normwC!#?u68eq_ind_r!yBy?set!yC0!uGjamap8!u%l>!u%'ettersF!#A{$_!u2k!v@@:set!#3qr!uF2A!uF-!t8&!zvf>!zv,GZcU=!#AY%_!z&%!t/u;pend!t,'!vHzH!#>}&!xj|!t?2C!t?0!xu~ersJ!#@H+!uU~!uU0E!tA2!uW~ersH!#Am&!x+~!x+1!t?0!uS~ersH!#C8&!uS~!uS1!t?0!uS~ersO!#D[1!uZ~!uZ0J!tF7!uar!#F-%3arr!#8/{!|u&!wo~!wo&D!{X$!wd~!wd/?!t;+!uK~ersD!#>+~!uK4!#<y2!t6zK!{A/!uR~!uR/F!tB3!uYb!#C{0;normw_bytes".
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

(** ZdDeflPostZcU.srep_at_after for the byte-normal twin normw X, without dsk_bytes of X *)
Lemma srep_at_after_n : forall (m m' : mem) L HA pv z ds S p gh z' X,
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' -> (zsrep_hz AddrU.f_zcalloc AddrU.f_zcfree) m' pv S z' -> ds_gzhead X = gh ->
  DS6u.ds6u_scalars m' S p X -> DS6u.ds6u_arrays m' S X -> TreeModel.tree_lens X ->
  DS6u.ds6u_windowA m' p X -> DS6u.ds6u_prevA m' p X -> DS6u.ds6u_headA m' p X -> DS6u.ds6u_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepU.dsk_ranges X -> ZdRepU.dsizesU X -> ZdRepU.dsk_inv X S p ->
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m' L HA pv z' (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflPostGZcU ()) [] "##JCp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1O1g002;S15Q10Q11Q!sA'pB1!t$$6Q16g002]Q15g003;!sA'g004NS17Q15Q17!s<'Q17g004lS18g006DS19!s9%7jQ17Q18Q19g0099g00:OS1:!tq/:mS1;!u01;!s%'2!s/12Q!uC'!s$5S1<!s51=Q!t6-!sn'!sJ2>g00;Rf;f9f8f7f6f5f4f3f2O<g00<0g00=9f<f;O3g00>FQ1=Q1>f<f9f6f3O6g00?]S1?!uc%@7S1@f3O1f5!sV$AWS1Af>!t$$4O4g00BkS1Bf?f9!sH&D>S1Cf6!wU$E[fAf:f7!s?$FoS1DfBf;f8!s6$HAS1EfCf<f9!s6$ISfDf=f:O3Q1?g00JeS1Fg00L7S1Gf;O1Q1Gf@O1!sF$!wr$F!t3$MYS1Hf<O1Q1HfA!sF5O=S1If=O1Q1IfB!sF5P_S1Jf>O1Q1JfC!sF5RAS1Kf?O1Q1KfD!sF+7g00SjS1L!s1%UBS1M!tm$2Q!s:$Q1MfEO1O2!sV'Q!sQ'VbS1N!tx$!sQ+NfF!sQ8X@S1O!u'$!sQ+OfG!sQ8Y^S1P!u6$!sQ+PfH!sQ%g00[CS1QfD!uH$\YS1RfE!s2$]lS1SfFfJfI!sN$_?fRfQfPfOfNfMfLfKfJfIfHg00`_S1TfGO1fFfEfDg00alS1U!t9$@g00bJfGg00d0S1VQ1P!tv$1S1WO2S1XO1S1Y!sQ$?Q17f0fJO3i201zpB0120S1ZQ!sq'fGO1Q1ZfCQ1Yg00e=fGQ1WO2O6!t6%flQ1XQ1VQ1M!t2'[O2S1\!uG$hM!sD$[!sV%!vA%@Q!u/%O1fIO3efBQ1AfQfKfJ!s?'4efAQ1BfQfK!s9'3ef@Q1C!sa+eg00j7fQfJfGf?O4f>Q1DfQ!sj,3ef=Q1E!s91g00kX!s[&<O4!u[$FQ1GQ!v1%]!s4$?Q1Ff0Q1GfMO1O3i211b!v6$1S1^!sY+!v6%^f;Q1]g00m7!v6-GQ!uu&nh!uu2!t;%!u:&Q1GfL!tf$!s|$!{J%Q1H!t\&_!s9,!{h+f0Q1H!tf'21o!tf$2S1`!sh1!tk%`f:Q1_g010T!tk-H!tk&12G!tk2!tO-!tp+H!tp7I!tp&a!tp:I!tp%!tk'b!sc1!tk%bf9Q1ag0145!tk-I!tk'5f!tk:I!tk-I!tk7J!tk&c!tk:J!tk1d!sc1!tk%df8Q1cg017R!tk-J!tk'9C!tk:J!tk-J!tk7K!tk&e!tk:K!tk1f!sc1!tk%ff7Q1eg01:o!tk-K!tk'<g!tk:K!tk-K!tk,g01>ZS1gQ1[Q1g!#4v-f0O2S1h!#6@+M!#4o$i231a!tq$3f6Q1M!tH'?n!~K5!sa&!tI+!#77-L!su%!v@%gQ1N!v;&i!tV-!tL+N!tL'!tG%S1j!s]+!v5%jf5Q1ig01AX!v5-N!tk'CE!tk;N!tk6N!tk4O!tk&k!tk7O!tk3l!s]+!tk%lf4Q1kg01Dm!tk-O!tk'FZ!tk;O!tk6O!tk4P!tk&m!tk7P!tk3n!s]'WQ1nf3Q1mg01HB!tg-P!tg'J6!tg;P!tg6P!tg+f2Q1Q!#7S+f1Q1R!#7b-1KefG!{Y%S!s>&fKfJO3eOTi242IV!t{$4i252SZ!s2$5i262RG!s2$6i272LB!s2$7i282LH!s2$8i292LP!s2$9i2:2LW!s2$:i2;3EB!sW%;i2<3EH!s3%<i2=3EP!s3%=i2>3EW!s3%>i2?3ES!s3%?i2@3PBA!s3$@i2A3HD!s3%Ai2B2P!s2%Bi2C2W!s2%Ci2D2TL!s2$Di2E2AR!s2$Ei2F2SC!s2$Fi2G2GX!s2$Gi2H3ZS'!s3$Hi2I2WM!s2$Ii2J2S!s{%Ji2K1!sV%Ki2L2z!sU%Li2M2gh!s2$Mi2N1p!s1$Ni2O1S!s1$Oi2P2ds!s2$!v=%0i2Q2pv!s2$Qi2R2H!t1%Ri2S1!u,%Si2T2m!t1%Ti2U1m!s1$Uo").
Qed.

(** ZdDeflPostZcU.srep_at_run with deflate_core_g gzh as the model of the run *)
Lemma srep_at_run_g : forall (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv ma
    (gzh : gz_header),
  let X := fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' ->
  DeflBlkApi6u.ZR6u m' S p (ZdDeflRepZcU.zp_of inp outp resv) X ->
  DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  zmsgU (cs_msg (ds_strm X)) = Some ma ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepU.dsk_ranges X -> dinv_m X ->
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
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
